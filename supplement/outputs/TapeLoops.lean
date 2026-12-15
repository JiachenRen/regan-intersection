import TapeFunctions

/-! Bounded iteration. The source argument supplies a trace of iterations,
its length and a bound on every intermediate value. The compiler
implements the loop without consulting the trace. -/
namespace Cofinal.Tape.TM
open W Letter
set_option autoImplicit false
set_option maxHeartbeats 1200000

inductive Walk (P : Condition) (F : Fn) (A : Lang) (B : Nat) : Nat → W → W → Prop where
  | done {x} : sz x ≤ B → P A x = false → Walk P F A B 0 x x
  | more {x y t} : sz x ≤ B → P A x = true → Walk P F A B t (F A x) y →
      Walk P F A B (t+1) x y

variable {P : Condition} {F H : Fn} {A : Lang} {B t : Nat} {x y : W}
theorem Walk.bound (h : Walk P F A B t x y) : sz y ≤ B := by
  induction h with
  | done b _ => exact b
  | more _ _ _ ih => exact ih
theorem Walk.execute {c d : Code} {i j : Nat}
    (hc : ∀ s, Step A c (pack s) (P A s.1).toNat (pack s) (vol s^i))
    (hd : ∀ s, Step A d (pack s) 0 (pack (F A s.1,s.2)) (vol s^j))
    (z : W) (h : Walk P F A B t x y) :
    Step A (cycle (binary c (leave 1) d)) (regs x z 0 0) 0 (regs y z 0 0)
      ((B+sz z)^(i+j+1)*(t+1)) := by
  have h2 : 2 ≤ B+sz z := by have := two z; omega
  induction h with
  | @done x b e =>
    have a := hc (x,z)
    change Step A c (pack (x,z)) (P A x).toNat _ _ at a
    rw [e] at a
    have u' := branch_ok (yes:=d) (no:=leave 1) a (jump A (pack (x,z)) 1)
    rw [Nat.mul_one]
    exact (u'.finish (i:=0)).weaken (sum_pow h2 (Nat.pow_le_pow_left (Nat.add_le_add_right b _) i)
      (Nat.pow_pos (by omega)))
  | @more x y t b e _ ih =>
    have a := hc (x,z)
    change Step A c (pack (x,z)) (P A x).toNat _ _ at a
    rw [e] at a
    have u' := branch_ok (yes:=d) (no:=leave 1) a (hd (x,z))
    have r : vol (x,z) ≤ B+sz z := Nat.add_le_add_right b _
    have v := sum_pow h2 (Nat.pow_le_pow_left r i) (Nat.pow_le_pow_left r j)
    rw [Nat.mul_succ,Nat.add_comm]
    exact ((u'.weaken v).more ih)

theorem iterate (p : Decides P) (f : Realizes F) (k : Nat)
    (h : ∀ A x, ∃ t ≤ sz x^k, Walk P F A (sz x^k) t x (H A x)) : Realizes H := by
  obtain ⟨c,i,hc⟩ := p
  obtain ⟨d,j,hd⟩ := f
  let u' := k+1+1
  refine ⟨cycle (binary c (leave 1) d),u'*(i+j+1)+u',fun A s => ?_⟩
  obtain ⟨x,y⟩ := s
  obtain ⟨t,ht,hw⟩ := h A x
  have e := hw.execute (hc A) (j:=j) (d:=d) (fun s => (hd A s).1) y
  have hn := vol_two (x,y)
  have h1 : sz x^k+sz y ≤ vol (x,y)^u' :=
    sum_pow hn (Nat.pow_le_pow_left (Nat.le_add_right ..) _)
      (by rw [Nat.pow_one]; exact Nat.le_add_left ..)
  have h2 : t+1 ≤ vol (x,y)^u' := by have := two y; omega
  refine ⟨e.weaken (prod_pow (iter_pow h1) h2),?_⟩
  have h3 : vol (firstArg H A (x,y)) ≤ sz x^k+sz y := Nat.add_le_add_right hw.bound _
  exact h3.trans (h1.trans (grow hn (Nat.le_add_left ..)))

theorem numbered : Realizes (fun _ x => u (num x)) := decr.comp incr
theorem numZero : Decides (fun _ x => decide (num x=0)) := by
  have h := zeroQ.on numbered
  simpa only [W.u.injEq] using h
theorem Decides.neg (h : Decides P) : Decides (fun A x => !(P A x)) := by
  obtain ⟨c,k,hc⟩ := h
  refine ⟨route c (fun i => if i=0 then 1 else 0),k,fun A s => ?_⟩
  have a := (hc A s).route (b:=fun i => if i=0 then 1 else 0)
  dsimp only
  cases e : P A s.1 <;> rw [e] at a <;> exact a
theorem Decides.bit (h : Decides P) : Realizes (fun A x => u (P A x).toNat) := by
  have a := Realizes.cond h (constant (u 1)) (constant (u 0))
  convert a using 1
  funext A x; cases P A x <;> rfl
theorem Decides.conj {Q : Condition} (a : Decides P) (b : Decides Q) :
    Decides (fun A x => P A x && Q A x) := by
  have h := zeroQ.neg.on (Realizes.cond a b.bit (constant (u 0)))
  convert h using 1
  funext A x; cases P A x <;> cases Q A x <;> rfl

def active : Condition := fun _ x => !(decide (num (l x) = 0))
theorem active_ok : Decides active := (numZero.on left).neg
def lookupNext : Fn := fun _ x => p (u (num (l x)-1)) (r (r x))
def times (f : W → W) : Nat → W → W
  | 0, x => x
  | n+1,x => times f n (f x)
def seek (x : W) : W := times (fun w => lookupNext nilO w) (num (l x)) x
theorem lookupNext_ok : Realizes lookupNext := (decr.comp left).pair (right.comp right)

theorem nwalk (F : W → W) (dec : ∀ x, 0 < num (l x) →
    num (l (F x))+1 = num (l x) ∧ sz (F x) ≤ sz x)
    (x : W) (A : Lang) (b : sz x ≤ B) :
    Walk active (fun _ => F) A B (num (l x)) x (times F (num (l x)) x) := by
  generalize h : num (l x) = t
  induction t generalizing x with
  | zero =>
    exact .done b (by simp [active,h])
  | succ t ih =>
    obtain ⟨e,f⟩ := dec x (by omega)
    rw [times]
    exact .more b (by simp [active,h]) (ih (F x) (f.trans b) (by omega))

theorem seek_ok : Realizes (fun _ x => seek x) := by
  apply iterate active_ok lookupNext_ok 1
  intro A x
  have h1 := small x
  have h2 := small (l x)
  rw [Nat.pow_one]
  refine ⟨num (l x),by omega,nwalk (lookupNext nilO) ?_ x A (Nat.le_refl _)⟩
  intro w pos
  cases w with
  | u v => simp [l,num] at pos
  | p a b =>
    have h := small a; have j := small b
    change 0 < num a at pos
    change num a - 1 + 1 = num a ∧ num a - 1 + 2 + sz (r b) ≤ sz a + sz b
    omega
theorem seek_answer (x : W) : l (r (seek x)) = fetch (num (l x)) (r x) := by
  unfold seek
  generalize h : num (l x) = t
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [times,fetch]
    exact ih (lookupNext nilO x) (by change num (l x)-1=t; omega)
theorem fetch_ok : Realizes (fun _ x => fetch (num (l x)) (r x)) := by
  simp only [← seek_answer]; exact left.comp (right.comp seek_ok)


def bothDown : W → W := fun x => p (u (num (l x)-1)) (u (num (r x)-1))
def subtract (x : W) := times bothDown (num (l x)) x
theorem sub_loop : Realizes (fun _ x => subtract x) := by
  apply iterate active_ok ((decr.comp left).pair (decr.comp right)) 1
  intro A x
  have h1 := small x; have h2 := small (l x)
  rw [Nat.pow_one]
  refine ⟨num (l x),by omega,nwalk bothDown ?_ x A (Nat.le_refl _)⟩
  intro w pos
  cases w with
  | u v => simp [l,num] at pos
  | p a b =>
    have h := small a; have j := small b
    change 0 < num a at pos
    change num a-1+1=num a ∧ num a-1+2+(num b-1+2) ≤ sz a+sz b
    omega
theorem sub_answer (x : W) : num (r (subtract x)) = num (r x)-num (l x) := by
  unfold subtract
  generalize h : num (l x) = t
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [times,ih (bothDown x) (by change num (l x)-1=t; omega)]
    change num (r x)-1-t = _
    omega
theorem minusNum : Realizes (fun _ x => u (num (r x)-num (l x))) := by
  simp only [← sub_answer]; exact numbered.comp (right.comp sub_loop)
theorem compareNum : Decides (fun _ x => decide (num (r x) ≤ num (l x))) := by
  have h := zeroQ.on minusNum
  simpa only [W.u.injEq,Nat.sub_eq_zero_iff_le] using h
theorem Realizes.lessEq {f g : Fn} (a : Realizes f) (b : Realizes g) :
    Decides (fun A x => decide (num (f A x) ≤ num (g A x))) :=
  compareNum.on (b.pair a)
theorem Realizes.equalNum {f g : Fn} (a : Realizes f) (b : Realizes g) :
    Decides (fun A x => decide (num (f A x)=num (g A x))) := by
  have h := (a.lessEq b).conj (b.lessEq a)
  convert h using 1
  funext A x
  simp [le_antisymm_iff]
theorem Realizes.numIs {f : Fn} (a : Realizes f) (n : Nat) :
    Decides (fun A x => decide (num (f A x)=n)) :=
  a.equalNum (constant (u n))

def sizeBody : Code := walk 0 fun _ => pop 0 ;;ₘ push 2 inc
def sizeState (w : Stack) (n : Nat) (y : W) : Bank :=
  {a:=w,b:=spell y,c:=spell (u n)}
theorem sizeWalk (A : Lang) (xs : Stack) (n : Nat) (y : W) :
    Step A (cycle sizeBody) (sizeState xs n y) 0 (sizeState [] (n+xs.length) y)
      (3*xs.length+2) := by
  induction xs generalizing n with
  | nil => exact walk_nil A rfl
  | cons x xs ih =>
    let s := sizeState (x::xs) n y
    let v := sizeState xs n y
    have e : Step A sizeBody s 0 (sizeState xs (n+1) y) 3 := by
      have a : v.put 2 (inc::v.get 2)=sizeState xs (n+1) y := by
        simp only [sizeState,inc_spell]; rfl
      rw [← a]
      exact walk_cons (s:=s) (i:=0) (x:=x) (xs:=xs) (t:=2) rfl
        ((del A s 0 (x:=x) (xs:=xs) rfl).andThen (ins A v 2 inc))
    rw [List.length_cons,show n+(xs.length+1)=n+1+xs.length by omega]
    exact (e.more (ih (n+1))).weaken (by omega)
theorem sizeFn : Realizes (fun _ x => u (sz x)) := by
  apply basic (fun x y => (u (sz x),y))
    (many 2 (spell (u 1)) ;;ₘ cycle sizeBody ;;ₘ drain 2 3 ;;ₘ drain 3 0) 0
  · intro A x y
    have h := many_ok A (regs x y 0 0) 2 (spell (u 1))
    have e := sizeWalk A (spell x) 1 y
    rw [Nat.add_comm 1,spell_length] at e
    let s := sizeState [] (sz x) y
    let v := {s with c:=[],d:=(spell (u (sz x))).reverse}
    have a := rev_empty A s 2 3 (spell (u (sz x))) (by decide) rfl rfl
    have b := restore_empty A v 3 0 (spell (u (sz x))) (by decide) rfl rfl
    exact (h.andThen (e.andThen (a.andThen b))).weaken
      (by have := spell_length x; have := spell_length (u (sz x)); have := spell_length (u 1)
          simp only [sz] at *; unfold tax; omega)
  · intro x y; simp only [vol,sz,tax]; omega

theorem Realizes.guarded {f g : Fn} (a : Realizes f) (b : Realizes g) :
    Decides (fun A x => cut (num (g A x)) A (f A x)) := by
  have h := ((sizeFn.comp a).lessEq b).conj (queryQ.on a)
  convert h using 1
  funext A x
  change (if sz (f A x) ≤ num (g A x) then A (f A x) else false) =
    (decide (sz (f A x) ≤ num (g A x)) && A (f A x))
  split <;> simp_all
end Cofinal.Tape.TM
