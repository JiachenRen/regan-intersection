import TapeClock

/-! Assembly of a finite conventional multitape machine from a tree
instruction table and an exponent. Out-of-table jumps lead to rejection. -/
namespace Cofinal.Tape.TM
open W Letter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def go (c : Code) (j : Nat) := route c fun _ => j
def test (c : Code) (j k : Nat) := route c fun i => if i=1 then j else k
def action (j k : Nat) : Nat → Code
  | 0 => stop false
  | 1 => stop true
  | 2 => go swapAB j
  | 3 => go (embed k) j
  | 4 => go downA j
  | 5 => go downB j
  | 6 => go upA j
  | 7 => test leftZero j k
  | 8 => test clip j k
  | 9 => choose j k
  | 10 => test isZero j k
  | 11 => go minus j
  | 12 => go plus j
  | 13 => go upB j
  | 14 => go dropA j
  | _ => test isPair j k

def gate (c : Code) : Code :=
  link (link (peek 5) (stop false) (fun i pc f => if i=0 then pc else f i))
    (pop 5 ;;ₘ c) (fun _ pc _ => pc)
def assemble (op : W) := gate (action (num (l (r op))) (num (r (r op))) (num (l op)))
def width (e : W) := (List.range (sz e+1)).foldr
  (fun q n => (assemble (fetch q e)).len+n) 1
def addr (e : W) (k j : Nat) := (boot k).len+min j (sz e)*width e
def slot (e : W) (k i : Nat) : Op 8 :=
  if i < (boot k).len then (boot k).emit 0 (addr e k) i
  else
    let h := i-(boot k).len
    let q := h/width e
    (assemble (fetch q e)).emit (addr e k q) (addr e k) (h%width e)
def machine (e : W) (k : Nat) : Machine 8 :=
  (List.range ((boot k).len+(sz e+1)*width e)).map (slot e k)

theorem beyond (e : W) (q : Nat) (h : sz e ≤ q) : fetch q e = u 0 := by
  induction q generalizing e with
  | zero => have := two e; omega
  | succ q ih =>
    rw [fetch]
    cases e with
    | u n =>
      suffices ∀ a, fetch a (u 0) = u 0 from this q
      intro a; induction a with
      | zero => rfl
      | succ _ ha => exact ha
    | p a b =>
      have := two a
      simp only [sz] at h
      exact ih b (by omega)
theorem fetch_le (e : W) (q : Nat) : sz (fetch q e) ≤ sz e := by
  induction q generalizing e with
  | zero => exact (small e).1
  | succ q ih => exact (ih (r e)).trans (small e).2.1
theorem clamped (e : W) (q : Nat) : fetch (min q (sz e)) e = fetch q e := by
  rcases Nat.le_total q (sz e) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,beyond e _ h,beyond e _ (Nat.le_refl _)]
theorem within (e : W) (q : Nat) : (assemble (fetch q e)).len ≤ width e := by
  rw [← clamped]
  have h : min q (sz e) ∈ List.range (sz e+1) := List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.min_le_right ..))
  unfold width
  generalize List.range (sz e+1) = l at h ⊢
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with he|he
    · rw [he]; exact Nat.le_add_right ..
    · exact (ih he).trans (Nat.le_add_left ..)
theorem location (e : W) (k i : Nat) (h : i < (boot k).len+(sz e+1)*width e) :
    instr (machine e k) i = slot e k i := by
  unfold instr machine
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa only [List.length_range] using h),
    List.getElem_range]
  rfl
theorem prologue (e : W) (k : Nat) : At (machine e k) 0 (addr e k) (boot k) := by
  intro i h; rw [Nat.zero_add,location _ _ _ (by omega),slot,if_pos h]
theorem linked (e : W) (k q : Nat) :
    At (machine e k) (addr e k q) (addr e k) (assemble (fetch q e)) := by
  intro i hi
  have h := Nat.lt_of_lt_of_le hi (within e q)
  let a := min q (sz e)
  have hl := Nat.mul_le_mul_right (width e) (show a≤sz e from Nat.min_le_right ..)
  have hb : 0 < width e := by omega
  have m : (a * width e+i) / width e = a := by
    rw [Nat.add_comm,Nat.mul_comm a,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt h,Nat.zero_add]
  have r1 : (a * width e+i) % width e = i := by
    rw [Nat.add_comm,Nat.mul_comm a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  have a1 : addr e k q = (boot k).len+a*width e := rfl
  rw [a1,location _ _ _ (by rw [Nat.succ_mul]; omega),slot,if_neg (by omega)]
  dsimp only
  rw [show (boot k).len+a*width e+i-(boot k).len=a*width e+i by omega,m,r1]
  have hq : addr e k a = addr e k q := by
    unfold addr; rw [min_eq_left (show a ≤ sz e from Nat.min_le_right ..)]
  rw [hq,show fetch a e = fetch q e from clamped e q]; rfl

variable {M : Machine 8} {pc : Nat} {f : Nat → Nat} {p : Code} {v : Store 8}
theorem halt {b : Bool} (h : At M pc f (stop b)) (A : Lang) (d : Bool) (s : Bank)
    (v : Store 8) (g : Nat) (pos : 0 < g) :
    eval M A d g (config pc s.data v) = some b := by
  cases g with
  | zero => omega
  | succ g => rw [eval,show (config pc s.data v).pc=pc from rfl,firstSlot h]; rfl
theorem expired (h : At M pc f (gate p)) (A : Lang) (d : Bool) (a b : W)
    (G g : Nat) (rep : Represents (regs a b 0 G).data v) (hg : 5 ≤ g) :
    eval M A d g (config pc (regs a b 0 G).data v) = some false := by
  let s := regs a b 0 G
  obtain ⟨k,w,hk,_,eq⟩ := peek_ok A s.data 5 M pc _ (At.prev (At.prev h)) d v rep g (by omega)
  exact eq.trans (halt (At.next (At.prev h)) A d s w k (by omega))
theorem paid (h : At M pc f (gate p)) (A : Lang) (d : Bool) (a b : W)
    (t G g : Nat) (rep : Represents (regs a b (t+1) G).data v) (hg : 8 ≤ g) :
    ∃ k w q, g ≤ k+8 ∧ At M q f p ∧ Represents (regs a b t G).data w ∧
      eval M A d g (config pc (regs a b (t+1) G).data v) =
      eval M A d k (config q (regs a b t G).data w) := by
  let s := regs a b (t+1) G
  obtain ⟨m,z,hm,hr,eq⟩ := peek_ok A s.data 5 M pc _ (At.prev (At.prev h)) d v rep g (by omega)
  obtain ⟨k,w,hk,hw,e⟩ := del A s 5 (x:=zero) (xs:=marks t) rfl
    M _ _ (At.prev (At.next h)) d z hr m (by omega)
  exact ⟨k,w,_,by omega,At.next (At.next h),hw,eq.trans e⟩
end Cofinal.Tape.TM
