import TapeQuery

/-! Construction of a unary clock, including the independent query
cutoff. The exponent controls only the finite program. -/
namespace Cofinal.Tape.TM
open W Letter
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable (A : Lang)

def loadOne (x : Letter) : Code := push 2 x ;;ₘ push 7 zero
def inputBody : Code := select readIn (leave 1) (loadOne zero) (loadOne inc) (loadOne node)
def loading (xs ys : Stack) : Bank :=
  {input:=xs,c:=ys.reverse,h:=marks (ys.length+1)}
theorem read_ok (xs ys : Stack) :
    Step A (cycle inputBody) (loading xs ys) 0 (loading [] (ys++xs)) (3*xs.length+2) := by
  induction xs generalizing ys with
  | nil =>
    rw [List.append_nil]
    apply Passes.finish (i:=0)
    exact (input_ok A (loading [] ys).data).select (idx_lt _) (jump A (loading [] ys) 1)
  | cons x xs ih =>
    let s := loading (x::xs) ys
    let r := loading xs ys
    let v := {r with c:=x::ys.reverse}
    have h : Step A (loadOne x) r 0 (loading xs (ys++[x])) 2 := by
      simp only [loading,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.singleton_append,List.length_append,List.length_singleton]
      exact (ins A r 2 x).andThen (ins A v 7 zero)
    have e : Step A inputBody s 0 (loading xs (ys++[x])) 3 := by
      apply (input_ok A s.data).select (l:=2) (idx_lt _)
      cases x <;> exact h
    have q := e.more (ih (ys++[x]))
    simp only [List.append_assoc,List.singleton_append] at q
    exact q.weaken (by rw [List.length_cons]; omega)

def forkMarks (i j k : Port) : Code :=
  cycle (walk i fun _ => pop i ;;ₘ push j zero ;;ₘ push k zero)
def copyMarks (i j k : Port) := forkMarks i j k ;;ₘ drain k i

variable {i j k : Port}
theorem fork_ok (s : Bank) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (n a b : Nat) (hi : s.get i = marks n) (hj : s.get j=marks a) (hk : s.get k=marks b) :
    Step A (forkMarks i j k) s 0 (((s.put i []).put j (marks (a+n))).put k (marks (b+n)))
      (4*n+2) := by
  induction n generalizing s a b with
  | zero =>
    simp only [Nat.add_zero,show s.put i []=s by rw [show []=s.get i from hi.symm,write_back],
      ← hj,← hk,write_back]
    exact walk_nil A hi
  | succ n ih =>
    rw [marks_succ] at hi
    let r := s.put i (marks n)
    let v := r.put j (marks (a+1))
    let w := v.put k (marks (b+1))
    have j1 := ins A r j zero
    have k1 := ins A v k zero
    rw [show r.get j=marks a by simp [r,read_other _ _ ij,hj],← marks_succ] at j1
    rw [show v.get k=marks b by simp [v,r,read_other _ _ jk,read_other _ _ ik,hk],
        ← marks_succ] at k1
    have h : Step A (walk i fun _ => pop i ;;ₘ push j zero ;;ₘ push k zero) s 0 w 4 :=
      walk_cons (t:=3) hi ((del A s i hi).andThen (j1.andThen k1))
    have z := ih w (a+1) (b+1)
      (by simp only [w,v,r,read_other _ _ ik.symm,read_other _ _ ij.symm,read_same])
      (by simp only [w,v,read_other _ _ jk.symm,read_same])
      (read_same ..)
    simp only [w,v,r,commute _ _ _ ik.symm,commute _ _ _ ij.symm,
      commute _ _ _ jk.symm,rewrite_same] at z
    rw [show a+1+n=a+(n+1) by omega,show b+1+n=b+(n+1) by omega] at z
    exact (h.more z).weaken (by omega)
theorem move_ok (s : Bank) (ij : i≠j) (n : Nat) (hi : s.get i=marks n) (hj : s.get j=[]) :
    Step A (drain i j) s 0 ((s.put i []).put j (marks n)) (3*n+2) := by
  simpa only [marks_rev,marks_len] using rev_empty A s i j (marks n) ij hi hj
theorem copy_ok (s : Bank) (ij : i≠j) (ik : i≠k) (jk : j≠k) (n a : Nat)
    (hi : s.get i = marks n) (hj : s.get j=marks a) (hk : s.get k=[]) :
    Step A (copyMarks i j k) s 0 (s.put j (marks (a+n))) (7*n+4) := by
  have h := fork_ok A s ij ik jk n a 0 hi hj hk
  rw [Nat.zero_add] at h
  let v := ((s.put i []).put j (marks (a+n))).put k (marks n)
  have e := move_ok A v ik.symm n (read_same ..)
    (by simp only [v,read_same,read_other _ _ ik.symm,read_other _ _ ij.symm])
  have u' := h.andThen e
  have hki : s.put k []=s := by rw [← hk,write_back]
  have hii : s.put i (marks n)=s := by rw [← hi,write_back]
  simp only [v,rewrite_same,commute _ _ _ jk,commute _ _ _ ik,commute _ _ _ ij.symm,
    hki,hii] at u'
  exact u'.weaken (by omega)

def multiply : Code :=
  cycle (walk 5 fun _ => pop 5 ;;ₘ copyMarks 7 4 3) ;;ₘ drain 4 5
def counting (x : W) (v a : Nat) : Bank :=
  {a:=spell x,b:=[zero],m:=marks a,f:=marks v,h:=marks (sz x)}
def per (n : Nat) := 7*n+6
theorem copies (x : W) (v a : Nat) :
    Step A (cycle (walk 5 fun _ => pop 5 ;;ₘ copyMarks 7 4 3)) (counting x v a) 0
      (counting x 0 (a+v*sz x)) (per (sz x)*v+2) := by
  induction v generalizing a with
  | zero => simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero]; exact walk_nil A rfl
  | succ v ih =>
    let s := counting x (v+1) a
    let r := counting x v a
    have k := copy_ok A r (i:=7) (j:=4) (k:=3) (by decide) (by decide) (by decide)
      (sz x) a rfl rfl rfl
    have h := walk_cons (act:=fun _ => pop 5 ;;ₘ copyMarks 7 4 3) (s:=s) (i:=5)
      (x:=zero) (xs:=marks v) (t:=1+(7*sz x+4)) rfl
      ((del A s 5 (x:=zero) (xs:=marks v) rfl).andThen k)
    have e := h.more (ih (a+sz x))
    rw [show a+sz x+v*sz x=a+(v+1)*sz x by rw [Nat.succ_mul]; omega] at e
    exact e.weaken (by rw [Nat.mul_succ]; unfold per; omega)
theorem multiply_ok (x : W) (v : Nat) :
    Step A multiply (counting x v 0) 0 (counting x (v*sz x) 0)
      (10*(v*sz x)+6*v+4) := by
  have h := copies A x v 0
  rw [Nat.zero_add] at h
  have e := move_ok A (counting x 0 (v*sz x)) (i:=4) (j:=5) (by decide)
    (v*sz x) rfl rfl
  exact (h.andThen e).weaken
    (by unfold per; rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (sz x) v]; omega)


def raiseClock : Nat → Code
  | 0 => leave 0
  | k+1 => raiseClock k ;;ₘ multiply
theorem raise_ok (x : W) (k : Nat) :
    Step A (raiseClock k) (counting x 1 0) 0 (counting x (sz x ^ k) 0)
      (20*(k+1)*sz x^k) := by
  induction k with
  | zero =>
    rw [Nat.pow_zero]
    exact (jump A _ 0).weaken (by decide)
  | succ k ih =>
    have hp := two x
    have p : 0 < sz x^k := Nat.pow_pos (by omega)
    have a : sz x^k ≤ sz x^k*sz x := Nat.le_mul_of_pos_right _ (by omega)
    have b := Nat.mul_le_mul_left (20*(k+1)) a
    rw [Nat.pow_succ]
    exact (ih.andThen (multiply_ok A x (sz x^k))).weaken
      (by rw [Nat.mul_succ 20 (k+1),Nat.add_mul]; omega)

def setUp : Code := push 7 zero ;;ₘ cycle inputBody ;;ₘ drain 2 0 ;;ₘ push 1 zero ;;ₘ push 5 zero
def init (x : W) : Bank := {input:=spell x}
theorem setUp_ok (x : W) : Step A setUp (init x) 0 (counting x 1 0) (6*sz x+7) := by
  have h := ins A (init x) 7 zero
  have e := read_ok A (spell x) []
  rw [List.nil_append] at e
  let w := loading [] (spell x)
  have k := restore_empty A w 2 0 (spell x) (by decide) rfl rfl
  let r : Bank := {a:=spell x,h:=marks ((spell x).length+1)}
  let v := {r with b:=[zero]}
  have z := h.andThen (e.andThen (k.andThen ((ins A r 1 zero).andThen (ins A v 5 zero))))
  have hs := spell_length x
  have eq : v.put 5 (zero::v.get 5) = counting x 1 0 := by
    change ({a:=spell x,b:=[zero],f:=[zero],h:=marks ((spell x).length+1)} : Bank) = _
    rw [hs]; rfl
  rw [eq] at z
  exact z.weaken (by omega)

def boot (k : Nat) := setUp ;;ₘ raiseClock k ;;ₘ clear 7 ;;ₘ copyMarks 5 6 3
def bootCost (k n : Nat) := 10*n+20+(20*(k+1)+7)*n^k
theorem boot_ok (x : W) (k : Nat) :
    Step A (boot k) (init x) 0 (regs x (u 0) (sz x^k) (sz x^k)) (bootCost k (sz x)) := by
  let s := counting x (sz x^k) 0
  have c := clear_ok A s 7 (xs:=marks (sz x)) rfl
  rw [marks_len] at c
  have e := copy_ok A (s.put 7 []) (i:=5) (j:=6) (k:=3) (by decide) (by decide)
    (by decide) (sz x^k) 0 rfl rfl rfl
  rw [Nat.zero_add] at e
  exact ((setUp_ok A x).andThen ((raise_ok A x k).andThen (c.andThen e))).weaken
    (by unfold bootCost; rw [Nat.add_mul]; omega)

theorem blank_ok (x : W) : Represents (init x).data (fun _ => ⟨[],[]⟩) := by
  rintro ⟨i,hi⟩
  have h : Holds [] ⟨[],[]⟩ := ⟨by simp [Zeros],[],by simp [Zeros],rfl⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact h
  | i+8 => omega
end Cofinal.Tape.TM
