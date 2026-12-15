import TapeBlocks

/-! Eight binary work tapes. Named fields expose disjointness of stack
operations definitionally at the call sites. -/
namespace Cofinal.Tape.TM
open W Letter
set_option autoImplicit false
set_option maxHeartbeats 1200000
abbrev Stack := List Letter
abbrev Port := Fin 8
abbrev Code := Block 8
structure Bank where
  a : Stack := []
  b : Stack := []
  c : Stack := []
  d : Stack := []
  m : Stack := []
  f : Stack := []
  g : Stack := []
  h : Stack := []
  input : Stack := []
  query : Stack := []

def Bank.get (s : Bank) (i : Port) : Stack := match i.val with
  | 0 => s.a | 1 => s.b | 2 => s.c | 3 => s.d | 4 => s.m | 5 => s.f | 6 => s.g | _ => s.h
def Bank.put (s : Bank) (i : Port) (x : Stack) : Bank := match i.val with
  | 0 => {s with a:=x} | 1 => {s with b:=x} | 2 => {s with c:=x}
  | 3 => {s with d:=x} | 4 => {s with m:=x} | 5 => {s with f:=x}
  | 6 => {s with g:=x} | _ => {s with h:=x}
def Bank.data (s : Bank) : Data 8 := ⟨s.input,s.query,s.get⟩
theorem Bank.ext {s r : Bank} (e : s.data = r.data) : s = r := by
  have h (i : Port) := congrArg (fun d => Data.tape d i) e
  have t := h 0; have u' := h 1; have v := h 2; have w := h 3
  have a := h 4; have b := h 5; have c := h 6; have d := h 7
  cases s; cases r
  simp only [Bank.data,Data.mk.injEq] at e
  simp only [Bank.data,Bank.get,Fin.val_zero,Fin.val_one] at t u' v w a b c d
  congr 1 <;> first | exact t | exact u' | exact v | exact w | exact a | exact b | exact c | exact d
                      | exact e.1 | exact e.2.1

theorem Bank.data_put (s : Bank) (i : Port) (x : Stack) :
    (s.put i x).data = s.data.set i x := by
  rcases i with ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    unfold Data.set Bank.data
    congr 1
    funext j; rcases j with ⟨j,hj⟩
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | j+8 => omega
  | i+8 => omega
variable {s z y : Bank} {A : Lang} {c p q : Code} {i j k : Port} {o t l : Nat}
@[simp] theorem read_same (s : Bank) (i : Port) (x : Stack) : (s.put i x).get i = x := by
  change (s.put i x).data.tape i = _
  simp [Bank.data_put,Data.set]
theorem read_other (s : Bank) (x : Stack) (h : i ≠ j) : (s.put i x).get j = s.get j := by
  change (s.put i x).data.tape j = _
  rw [Bank.data_put]; exact Function.update_noteq (Ne.symm h) _ _
@[simp] theorem write_back (s : Bank) (i : Port) : s.put i (s.get i) = s := by
  apply Bank.ext; rw [Bank.data_put]; simp [Data.set,Bank.data]
@[simp] theorem rewrite_same (s : Bank) (i : Port) (x y : Stack) :
    (s.put i x).put i y = s.put i y := by
  apply Bank.ext; simp only [Bank.data_put,Data.set,Function.update_idem]
theorem commute (s : Bank) (x y : Stack) (h : i ≠ j) :
    (s.put i x).put j y = (s.put j y).put i x := by
  apply Bank.ext; simp only [Bank.data_put,Data.set,Function.update_comm h]

abbrev Step (A : Lang) (p : Code) (s : Bank) (o : Nat) (z : Bank) (t : Nat) :=
  Passes A p s.data o z.data t
theorem ins (A : Lang) (s : Bank) (i : Port) (x : Letter) :
    Step A (push i x) s 0 (s.put i (x::s.get i)) 1 := by
  unfold Step; rw [Bank.data_put]; exact push_ok A s.data i x
theorem del (A : Lang) (s : Bank) (i : Port) {x : Letter} {xs : Stack} (h : s.get i=x::xs) :
    Step A (pop i) s 0 (s.put i xs) 1 := by
  unfold Step; rw [Bank.data_put]; exact pop_ok A s.data i h
theorem view (A : Lang) (s : Bank) (i : Port) {w : Stack} (h : s.get i = w) :
    Step A (peek i) s (idx w.head?) s 1 := by
  subst w; exact peek_ok A s.data i
def leave (o : Nat) : Code := out 0 o
theorem jump (A : Lang) (s : Bank) (o : Nat) : Step A (leave o) s o s 1 := out_ok A 0 o _
def inspect (i : Port) (e x y z : Code) := select (peek i) e x y z
def branchOn (e x y z : Code) (w : Stack) := arm e x y z (idx w.head?)
theorem see {e x b d : Code} {w : Stack} (h : s.get i = w)
    (r : Step A (branchOn e x b d w) s o z t) : Step A (inspect i e x b d) s o z (1+t) :=
  (view A s i h).select (idx_lt _) r

def marks (n : Nat) : Stack := List.replicate n zero
@[simp] theorem marks_zero : marks 0 = [] := rfl
theorem marks_succ (n : Nat) : marks (n+1) = zero :: marks n := List.replicate_succ _ _
def many (i : Port) : Stack → Code
  | [] => leave 0
  | x::xs => many i xs ;;ₘ push i x
theorem many_ok (A : Lang) (s : Bank) (i : Port) (xs : Stack) :
    Step A (many i xs) s 0 (s.put i (xs++s.get i)) (xs.length+1) := by
  induction xs with
  | nil => simp only [many,List.nil_append,write_back]; exact jump A s 0
  | cons x xs ih =>
    have h := ih.andThen (ins A (s.put i (xs++s.get i)) i x)
    simp only [read_same,rewrite_same] at h
    exact h


def walk (i : Port) (act : Letter → Code) :=
  inspect i (leave 1) (act zero) (act inc) (act node)
theorem walk_nil {act : Letter → Code} (A : Lang) (h : s.get i = []) :
    Step A (cycle (walk i act)) s 0 s 2 := by
  apply Passes.finish (i:=0)
  exact see h (jump A s 1)
theorem walk_cons {act : Letter → Code} {x : Letter} {xs : Stack}
    (h : s.get i = x::xs) (r : Step A (act x) s 0 z t) :
    Step A (walk i act) s 0 z (1+t) := by
  apply see h
  cases x <;> exact r

def clear (i : Port) := cycle (walk i fun _ => pop i)
theorem clear_ok (A : Lang) (s : Bank) (i : Port) {xs : Stack} (h : s.get i=xs) :
    Step A (clear i) s 0 (s.put i []) (2*xs.length+2) := by
  induction xs generalizing s with
  | nil =>
    rw [show s.put i [] = s by rw [← h,write_back]]
    exact walk_nil A h
  | cons x xs ih =>
    have k := ih (s.put i xs) (read_same ..)
    rw [rewrite_same] at k
    exact ((walk_cons (act:=fun _ => pop i) h (del A s i h)).more k).weaken
      (by rw [List.length_cons]; omega)

def drain (i j : Port) := cycle (walk i fun x => pop i ;;ₘ push j x)
theorem drain_ok (A : Lang) (s : Bank) {i j : Port} (ne : i ≠ j)
    {xs : Stack} (h : s.get i=xs) :
    Step A (drain i j) s 0 ((s.put i []).put j (xs.reverse++s.get j)) (3*xs.length+2) := by
  induction xs generalizing s with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,show s.put i [] = s by rw [← h,write_back],write_back]
    exact walk_nil A h
  | cons x xs ih =>
    let r := (s.put i xs).put j (x::s.get j)
    have a : Step A (walk i (fun t => pop i ;;ₘ push j t)) s 0 r 3 := by
      apply walk_cons (t:=2) h
      have b := (del A s i h).andThen (ins A (s.put i xs) j x)
      rw [read_other _ _ ne] at b
      exact b
    have b := ih r (by simp [r,read_other _ _ ne.symm])
    simp only [r,read_same,commute _ _ _ ne.symm,rewrite_same] at b
    have e := a.more b
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact e.weaken (by omega)

-- A segment executes a known number of iterations of a particular cycle,
-- leaving the loop guard to the continuation.
def Segment (A : Lang) (p : Code) (s z : Bank) (t : Nat) :=
  ∀ y o l, Step A (cycle p) z o y l → Step A (cycle p) s o y (t+l)
theorem segment (a : Step A p s 0 z t) : Segment A p s z t :=
  fun _ _ _ b => a.more b
theorem Segment.next (a : Segment A p s z t) (b : Segment A p z y l) :
    Segment A p s y (t+l) := by
  intro w o k e; rw [Nat.add_assoc]; exact a _ _ _ (b _ _ _ e)
theorem Segment.relax (a : Segment A p s z t) (e : t ≤ l) : Segment A p s z l :=
  fun w o k b => (a w o k b).weaken (Nat.add_le_add_right e _)

def takeAction (i j k : Port) (x : Letter) : Code :=
  pop i ;;ₘ push j x ;;ₘ match x with
    | zero => pop k | inc => leave 0 | node => push k zero
def takeBody (i j k : Port) :=
  inspect k (leave 1) (walk i (takeAction i j k)) (leave 1) (leave 1)
def takeOne (i j k : Port) := push k zero ;;ₘ cycle (takeBody i j k)
def weight (m : Nat) : Letter → Nat
  | zero => m | inc => m+1 | node => m+2

theorem take_step (A : Lang) (s : Bank) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {x : Letter} {xs : Stack} {m : Nat} (h : s.get i=x::xs) (hc : s.get k=marks (m+1)) :
    Segment A (takeBody i j k) s
      (((s.put i xs).put j (x::s.get j)).put k (marks (weight m x))) 5 := by
  apply segment; unfold takeBody
  rw [marks_succ] at hc
  apply see (t:=4) hc
  apply walk_cons (act:=takeAction i j k) (t:=3) h
  have h1 := ins A (s.put i xs) j x
  rw [read_other _ _ ij] at h1
  let r := (s.put i xs).put j (x::s.get j)
  have h2 : r.get k = zero::marks m := by simp [r,read_other _ _ ik,read_other _ _ jk,hc]
  suffices Step A (match x with | zero => pop k | inc => leave 0 | node => push k zero)
      r 0 (r.put k (marks (weight m x))) 1 by
    cases x <;> exact (del A s i h).andThen (h1.andThen this)
  cases x with
  | zero => exact del A r k h2
  | inc =>
    change Step A (leave 0) r 0 (r.put k (marks (m+1))) 1
    rw [marks_succ,← h2,write_back]
    exact jump A r 0
  | node =>
    have h3 := ins A r k zero
    rw [h2] at h3
    exact h3


def arr (s : Bank) (i j k : Port) (X Y : Stack) (m : Nat) :=
  ((s.put i X).put j Y).put k (marks m)
theorem single_arr (A : Lang) (s : Bank) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : Letter) (xs ys : Stack) (m : Nat) :
    Segment A (takeBody i j k) (arr s i j k (x::xs) ys (m+1))
      (arr s i j k xs (x::ys) (weight m x)) 5 := by
  have h := take_step A (arr s i j k (x::xs) ys (m+1)) ij ik jk
    (x:=x) (xs:=xs) (m:=m)
    (by simp only [arr,read_other _ _ ik.symm,read_other _ _ ij.symm,read_same])
    (by simp only [arr,read_same])
  simp only [arr,read_other _ _ jk.symm,read_same,commute _ _ _ jk.symm,
    commute _ _ _ ik.symm,commute _ _ _ ij.symm,rewrite_same] at h
  exact h
theorem split_arr (A : Lang) (s : Bank) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : W) (xs ys : Stack) (m : Nat) :
    Segment A (takeBody i j k) (arr s i j k (spell x++xs) ys (m+1))
      (arr s i j k xs ((spell x).reverse++ys) m) (5*(spell x).length) := by
  induction x generalizing xs ys m with
  | u n =>
    induction n generalizing ys with
    | zero => exact single_arr A s ij ik jk zero xs ys m
    | succ n ih =>
      have e := (single_arr A s ij ik jk inc (spell (u n)++xs) ys m).next (ih (inc::ys))
      rw [show spell (u (n+1)) = inc::spell (u n) by simp [spell,List.replicate_succ]]
      simp only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
        List.length_cons]
      exact e.relax (by omega)
  | p a b u1 u2 =>
    have e := single_arr A s ij ik jk node (spell a++spell b++xs) ys m
    rw [List.append_assoc] at e
    have h := (e.next (u1 (spell b++xs) (node::ys) (m+1))).next
      (u2 xs ((spell a).reverse++node::ys) m)
    simp only [spell,List.cons_append,List.reverse_cons,List.reverse_append,List.append_assoc,
      List.singleton_append,List.length_cons,List.length_append]
    exact h.relax (by omega)
theorem take_ok (A : Lang) (s : Bank) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : W) {xs : Stack} (hs : s.get i=spell x++xs) (hk : s.get k=[]) :
    Step A (takeOne i j k) s 0 ((s.put i xs).put j ((spell x).reverse++s.get j))
      (5*(spell x).length+3) := by
  have a := ins A s k zero
  rw [hk] at a
  have h := split_arr A s ij ik jk x xs (s.get j) 0
  simp only [arr,← hs,write_back,marks_zero] at h
  have b : Step A (cycle (takeBody i j k))
      (((s.put i xs).put j ((spell x).reverse++s.get j)).put k []) 0
      (((s.put i xs).put j ((spell x).reverse++s.get j)).put k []) 2 := by
    apply Passes.finish (i:=0)
    apply see (t:=1) (read_same ..)
    exact jump A _ 1
  have e := a.andThen (h _ _ _ b)
  have cancel : s.put k [] = s := by rw [← hk,write_back]
  rw [commute _ _ _ jk,commute _ _ _ ik,cancel] at e
  exact e.weaken (by omega)
end Cofinal.Tape.TM
