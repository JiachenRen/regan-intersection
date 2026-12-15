import TapeRaw

/-! Materialized copies and composition for instructions whose operands
include program text supplied on the input tape. -/
namespace Cofinal.Tape.TM
open W Letter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def forkWord := cycle (walk (0 : Port) fun x => pop 0 ;;ₘ push 2 x ;;ₘ push 3 x)
def copyState (xs ys : Stack) (b : W) : Bank :=
  {a:=xs,b:=spell b,c:=ys,d:=ys}
theorem forkWord_ok (A : Lang) (xs ys : Stack) (b : W) :
    Step A forkWord (copyState xs ys b) 0 (copyState [] (xs.reverse++ys) b) (4*xs.length+2) := by
  induction xs generalizing ys with
  | nil => exact walk_nil A rfl
  | cons x xs ih =>
    let s := copyState (x::xs) ys b
    let r := copyState xs ys b
    let v := {r with c:=x::ys}
    have a : Step A (walk 0 fun u' => pop 0 ;;ₘ push 2 u' ;;ₘ push 3 u') s 0
        (copyState xs (x::ys) b) 4 :=
      walk_cons (s:=s) (i:=0) (x:=x) (xs:=xs) (t:=3) rfl
        ((del A s 0 (x:=x) (xs:=xs) rfl).andThen ((ins A r 2 x).andThen (ins A v 3 x)))
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (a.more (ih (x::ys))).weaken (by omega)
def save : Code := forkWord ;;ₘ drain 2 0 ;;ₘ drain 3 1 ;;ₘ push 1 node
theorem save_ok (A : Lang) (a b : W) :
    Step A save (regs a b 0 0) 0 (regs a (p a b) 0 0) (tax a b 0) := by
  let r := copyState [] (spell a).reverse b
  let s := {r with a:=spell a,c:=[]}
  let v := {s with b:=spell a++spell b,d:=[]}
  have h := forkWord_ok A (spell a) [] b
  rw [List.append_nil] at h
  have e := restore_empty A r 2 0 (spell a) (by decide) rfl rfl
  have j := restore A s 3 1 (spell a) (spell b) (by decide) rfl rfl
  exact (h.andThen (e.andThen (j.andThen (ins A v 1 node)))).weaken
    (by unfold tax; have := spell_length a; omega)

def vol (v : Reg) := sz v.1+sz v.2
def pack (v : Reg) := regs v.1 v.2 0 0
theorem vol_two (s : Reg) : 2 ≤ vol s := (two _).trans (Nat.le_add_right ..)
theorem sum_pow {x m n a b : Nat} (h : 2 ≤ x) (ha : a≤x^m) (hb : b≤x^n) :
    a+b ≤ x^(m+n+1) := by
  rw [Nat.pow_succ]
  have p := Nat.mul_le_mul_left (x^(m+n)) h
  have u' := ha.trans (grow h (Nat.le_add_right m n))
  have v := hb.trans (grow h (Nat.le_add_left n m))
  omega
theorem prod_pow {x m n a b : Nat} (ha : a≤x^m) (hb : b≤x^n) :
    a*b ≤ x^(m+n) := by rw [Nat.pow_add]; exact Nat.mul_le_mul ha hb
theorem const_pow {x : Nat} (h : 2 ≤ x) (n : Nat) : n ≤ x^n :=
  (low n).le.trans (Nat.pow_le_pow_left h _)
theorem linear_pow {x y : Nat} (h : 2 ≤ x) (a b : Nat) (e : y ≤ a*x+b) :
    y ≤ x^(a+1+b+1) :=
  e.trans (sum_pow h (prod_pow (const_pow h a) (show x≤x^1 by simp)) (const_pow h b))
theorem iter_pow {x m n a : Nat} (h : a ≤ x^m) : a^n ≤ x^(m*n) := by
  rw [Nat.pow_mul]; exact Nat.pow_le_pow_left h _
abbrev Map2 := Lang → Reg → Reg
def Computes (F : Map2) :=
  ∃ (c : Code) (k : Nat), ∀ A s,
    Step A c (pack s) 0 (pack (F A s)) (vol s^k) ∧ vol (F A s) ≤ vol s^k
abbrev Fn := Lang → W → W
def firstArg (f : Fn) : Map2 := fun A s => (f A s.1,s.2)
def Realizes (f : Fn) := Computes (firstArg f)
theorem Computes.seq {F G : Map2} (h : Computes F) (j : Computes G) :
    Computes (fun A s => G A (F A s)) := by
  obtain ⟨u',a,hu⟩ := h
  obtain ⟨v,b,hv⟩ := j
  refine ⟨u' ;;ₘ v,a+a*b+1,fun A s => ?_⟩
  obtain ⟨e,f⟩ := hu A s
  obtain ⟨m,n⟩ := hv A (F A s)
  have t := vol_two s
  have w := iter_pow (n:=b) f
  exact ⟨(e.andThen m).weaken (sum_pow t (Nat.le_refl _) w),
    n.trans (w.trans (grow t (by omega)))⟩
theorem basic (F : W → W → Reg) (c : Code) (k : Nat)
    (h : ∀ A a b, Step A c (regs a b 0 0) 0 (pack (F a b)) (tax a b k))
    (b : ∀ a b, vol (F a b) ≤ tax a b k) : Computes (fun _ s => F s.1 s.2) := by
  refine ⟨c,50+1+50*(k+1)+1,fun A s => ?_⟩
  have e : tax s.1 s.2 k ≤ vol s ^ (50+1+50*(k+1)+1) :=
    linear_pow (vol_two s) _ _ (by unfold tax vol; omega)
  exact ⟨(h A s.1 s.2).weaken e,(b s.1 s.2).trans e⟩

theorem duplicate : Computes (fun _ s => (s.1,p s.1 s.2)) :=
  basic (fun a b => (a,p a b)) save 0 save_ok (by intros; simp only [vol,sz,tax]; omega)
theorem reverseAB : Computes (fun _ s => (s.2,s.1)) :=
  basic (fun a b => (b,a)) swapAB 0 (fun A a b => swap_ok A a b 0 0)
    (by intros; simp only [vol,tax]; omega)
theorem closeA : Computes (fun _ s => (p (l s.2) s.1,r s.2)) :=
  basic (fun a b => (p (l b) a,r b)) upA 0 (fun A a b => upA_ok A a b 0 0)
    (by intro a b; simp only [vol,sz,tax]; have := split_size b; omega)
theorem closeB : Computes (fun _ s => (p s.1 (l s.2),r s.2)) :=
  basic (fun a b => (p a (l b),r b)) upB 0 (fun A a b => upB_ok A a b 0 0)
    (by intro a b; simp only [vol,sz,tax]; have := split_size b; omega)
theorem splitA : Computes (fun _ s => (r s.1,p (l s.1) s.2)) :=
  basic (fun a b => (r a,p (l a) b)) downA 0 (fun A a b => downA_ok A a b 0 0)
    (by intro a b; simp only [vol,sz,tax]; have := split_size a; omega)
theorem splitB : Computes (fun _ s => (l s.1,p (r s.1) s.2)) :=
  basic (fun a b => (l a,p (r a) b)) downB 0 (fun A a b => downB_ok A a b 0 0)
    (by intro a b; simp only [vol,sz,tax]; have := split_size a; omega)
theorem right : Realizes (fun _ x => r x) :=
  basic (fun a b => (r a,b)) dropA 0 (fun A a b => dropA_ok A a b 0 0)
    (by intro a b; simp only [vol,tax]; have := small a; omega)
theorem left : Realizes (fun _ x => l x) :=
  (splitB.seq reverseAB).seq ((show Computes _ from right).seq reverseAB)
theorem incr : Realizes (fun _ x => u (num x+1)) :=
  basic (fun a b => (u (num a+1),b)) plus 0 (fun A a b => plus_ok A a b 0 0)
    (by intro a b; simp only [vol,sz,tax]; have := small a; omega)
theorem decr : Realizes (fun _ x => u (num x-1)) :=
  basic (fun a b => (u (num a-1),b)) minus 0 (fun A a b => minus_ok A a b 0 0)
    (by intro a b; simp only [vol,sz,tax]; have := small a; omega)
theorem Realizes.comp {f g : Fn} (h : Realizes f) (j : Realizes g) :
    Realizes (fun A x => f A (g A x)) :=
  Computes.seq (F:=firstArg g) (G:=firstArg f) j h
theorem Realizes.pair {f g : Fn} (h : Realizes f) (j : Realizes g) :
    Realizes (fun A x => p (f A x) (g A x)) :=
  ((((duplicate.seq h).seq closeB).seq splitA).seq j).seq closeA


theorem ident : Realizes (fun _ x => x) := by
  refine ⟨leave 0,1,fun A s => ?_⟩
  rw [Nat.pow_one]
  exact ⟨(jump A _ 0).weaken (by have := vol_two s; omega),Nat.le_refl _⟩
theorem constant (v : W) : Realizes (fun _ _ => v) := by
  refine ⟨clear 0 ;;ₘ many 0 (spell v),3+1+(sz v+2)+1,fun A s => ?_⟩
  obtain ⟨x,y⟩ := s
  have h := clear_ok A (regs x y 0 0) 0 (xs:=spell x) rfl
  have j := many_ok A ((regs x y 0 0).put 0 []) 0 (spell v)
  rw [show ((regs x y 0 0).put 0 []).get 0=[] from rfl,List.append_nil] at j
  have h1 := spell_length x
  have h2 := spell_length v
  exact ⟨(h.andThen j).weaken (linear_pow (vol_two _) _ _ (by simp only [vol]; omega)),
    linear_pow (vol_two _) _ _ (by simp only [firstArg,vol];omega)⟩

abbrev Condition := Lang → W → Bool
def Decides (P : Condition) :=
  ∃ (c : Code) (k : Nat), ∀ A s, Step A c (pack s) (P A s.1).toNat (pack s) (vol s^k)
theorem zeroQ : Decides (fun _ x => decide (x=u 0)) := by
  refine ⟨isZero,1,fun A s => ?_⟩
  have h := isZero_ok A s.1 s.2 0 0
  rw [Nat.pow_one,show (decide (s.1=u 0)).toNat=(if s.1=u 0 then 1 else 0) by
    by_cases h : s.1=u 0 <;> simp [h]]
  exact h.weaken (vol_two s)
theorem pairQ : Decides (fun _ x => decide (x=p (l x) (r x))) := by
  refine ⟨isPair,1,fun A s => ?_⟩
  have h := isPair_ok A s.1 s.2 0 0
  rw [Nat.pow_one,show (decide (s.1=p (l s.1) (r s.1))).toNat=
      (if s.1=p (l s.1) (r s.1) then 1 else 0) by
    by_cases h : s.1=p (l s.1) (r s.1)
    · rw [if_pos h,decide_eq_true h]; rfl
    · rw [if_neg h,decide_eq_false h]; rfl]
  exact h.weaken (vol_two s)
theorem queryQ : Decides (fun A x => A x) := by
  refine ⟨drain 0 2 ;;ₘ transmit ;;ₘ ask,7+1+5+1,fun A s => ?_⟩
  obtain ⟨x,y⟩ := s
  have h := rev_empty A (regs x y 0 0) 0 2 (spell x) (by decide) rfl rfl
  have e := transmit_ok A y 0 0 (spell x).reverse [] []
  rw [List.reverse_reverse,List.append_nil,List.nil_append,List.length_reverse] at e
  have a := ask_ok A (emitting [] (spell x) (spell x).reverse y 0 0).data
  rw [show (emitting [] (spell x) (spell x).reverse y 0 0).data.query = writeQuery x from
    writeQuery_rev x,canonical_answer] at a
  exact (h.andThen (e.andThen a)).weaken (linear_pow (vol_two _) 7 5
    (by simp only [vol]; have := spell_length x; omega))
def binary (c no yes : Code) := select c no yes (leave 0) (leave 0)
theorem branch_ok {c no yes : Code} {s v w : Bank} {A : Lang} {o t n : Nat} {b : Bool}
    (h : Step A c s b.toNat v t) (u' : Step A (if b then yes else no) v o w n) :
    Step A (binary c no yes) s o w (t+n) := by
  cases b <;> exact h.select (by decide) u'
theorem unstack : Computes (fun _ s => (l s.2,r s.2)) :=
  closeA.seq left
theorem Decides.on {P : Condition} {f : Fn} (h : Decides P) (j : Realizes f) :
    Decides (fun A x => P A (f A x)) := by
  obtain ⟨a,i,ha⟩ := duplicate.seq (G:=firstArg f) j
  obtain ⟨b,k,hb⟩ := h
  obtain ⟨c,m,hc⟩ := unstack
  refine ⟨a ;;ₘ binary b (route c (fun _ => 0)) (route c (fun _ => 1)),
    i+i*(k+m+1)+1,fun A s => ?_⟩
  let v := (f A s.1,p s.1 s.2)
  obtain ⟨a1,a2⟩ := ha A s
  have h1 := hb A v
  have h2 := (hc A v).1
  have e : Step A (binary b (route c (fun _ => 0)) (route c (fun _ => 1))) (pack v)
      (P A (f A s.1)).toNat (pack s) (vol v^k+vol v^m) := by
    change Step A b (pack v) (P A (f A s.1)).toNat (pack v) _ at h1
    cases hq : P A (f A s.1) <;> rw [hq] at h1
    · exact h1.select (by decide) (h2.route (b:=fun _ => 0))
    · exact h1.select (by decide) (h2.route (b:=fun _ => 1))
  exact (a1.andThen e).weaken (sum_pow (vol_two s) (Nat.le_refl _) <|
    (sum_pow (vol_two v) (Nat.le_refl _) (Nat.le_refl _)).trans (iter_pow a2))
theorem Realizes.cond {f g : Fn} {P : Condition} (h : Decides P) (a : Realizes f) (b : Realizes g) :
    Realizes (fun A x => if P A x then f A x else g A x) := by
  obtain ⟨c,i,hc⟩ := h
  obtain ⟨y,j,hy⟩ := a
  obtain ⟨z,k,hz⟩ := b
  refine ⟨binary c z y,i+(j+k)+1,fun A s => ?_⟩
  have e := hc A s
  have v := vol_two s
  simp only [firstArg]
  cases he : P A s.1 <;> rw [he] at e
  · obtain ⟨a1,a2⟩ := hz A s
    exact ⟨(e.select (x:=z) (a:=y) (b:=leave 0) (w:=leave 0) (by decide) a1).weaken
      (sum_pow v (Nat.le_refl _) (grow v (by omega))),a2.trans (grow v (by omega))⟩
  · obtain ⟨a1,a2⟩ := hy A s
    exact ⟨(e.select (x:=z) (a:=y) (b:=leave 0) (w:=leave 0) (by decide) a1).weaken
      (sum_pow v (Nat.le_refl _) (grow v (by omega))),a2.trans (grow v (by omega))⟩
end Cofinal.Tape.TM
