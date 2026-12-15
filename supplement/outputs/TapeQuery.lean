import TapeRegisters

/-! The guard counts one more than the number of query symbols. Check
it before writing any part of the query. Restore the guard and both
registers in either outcome. -/
namespace Cofinal.Tape.TM
open Letter W
set_option autoImplicit false
set_option maxHeartbeats 1600000

def transmit : Code := cycle (walk 2 fun x => pop 2 ;;ₘ push 0 x ;;ₘ send x)
def emitting (xs ys zs : Stack) (b : W) (t g : Nat) : Bank :=
  {a:=ys,b:=spell b,c:=xs,f:=marks t,g:=marks g,query:=zs}

variable (A : Lang) (b : W) (t g : Nat)
theorem transmit_ok (xs ys zs : Stack) :
    Step A transmit (emitting xs ys zs b t g) 0
      (emitting [] (xs.reverse++ys) (zs++xs) b t g) (4*xs.length+2) := by
  induction xs generalizing ys zs with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.append_nil]
    exact walk_nil A rfl
  | cons x xs ih =>
    let s := emitting (x::xs) ys zs b t g
    let r := emitting xs ys zs b t g
    let u' := emitting xs (x::ys) zs b t g
    have h : Step A (walk 2 fun y => pop 2 ;;ₘ push 0 y ;;ₘ send y) s 0
        (emitting xs (x::ys) (zs++[x]) b t g) 4 := by
      apply walk_cons (s:=s) (i:=2) (t:=3) (x:=x) (xs:=xs) rfl
      exact (del A s 2 (x:=x) (xs:=xs) rfl).andThen
        ((ins A r 0 x).andThen (send_ok A u'.data x))
    have w := h.more (ih (x::ys) (zs++[x]))
    simp only [List.append_assoc,List.singleton_append] at w
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact w.weaken (by omega)

def decBoth (x : Letter) : Code := pop 6 ;;ₘ push 3 zero ;;ₘ pop 0 ;;ₘ push 2 x
def guardBody : Code := inspect 6 (leave 1)
  (inspect 0 (leave 2) (decBoth zero) (decBoth inc) (decBoth node)) (leave 1) (leave 1)
def checking (xs ys : Stack) (b : W) (t g : Nat) : Bank :=
  {a:=xs,b:=spell b,c:=ys.reverse,d:=marks ys.length,f:=marks t,g:=marks g}
def validCut (xs : Stack) (g : Nat) : Nat := if xs.length < g then 1 else 0
theorem guard_ok (xs ys : Stack) (g : Nat) :
    ∃ ps rs m, ys++xs=ps++rs ∧ g+ys.length=m+ps.length ∧
      (xs.length < g → rs=[]) ∧
      Step A (cycle guardBody) (checking xs ys b t g) (validCut xs g)
        (checking rs ps b t m) (6*xs.length+3) := by
  induction xs generalizing ys g with
  | nil =>
    refine ⟨ys,[],g,rfl,rfl,fun _ => rfl,?_⟩
    cases g with
    | zero =>
      have e : Step A guardBody (checking [] ys b t 0) 1 (checking [] ys b t 0) 2 :=
        see (i:=6) (w:=[]) (t:=1) rfl (jump A _ 1)
      exact (e.finish (i:=0)).weaken (by decide)
    | succ g =>
      have e : Step A guardBody (checking [] ys b t (g+1)) 2 (checking [] ys b t (g+1)) 3 :=
        see (i:=6) (w:=zero::marks g) (t:=2) rfl
          (see (i:=0) (w:=[]) (t:=1) rfl (jump A _ 2))
      rw [show validCut [] (g+1) = 1 by simp [validCut]]
      exact e.finish (i:=1)
  | cons x xs ih =>
    cases g with
    | zero =>
      refine ⟨ys,x::xs,0,rfl,rfl,by simp,?_⟩
      have e : Step A guardBody (checking (x::xs) ys b t 0) 1 (checking (x::xs) ys b t 0) 2 :=
        see (i:=6) (w:=[]) (t:=1) rfl (jump A _ 1)
      exact (e.finish (i:=0)).weaken (by omega)
    | succ g =>
      let s := checking (x::xs) ys b t (g+1)
      let r := {s with g:=marks g}
      let u' := {r with d:=zero::marks ys.length}
      let v := {u' with a:=xs}
      have e : Step A (decBoth x) s 0 (checking xs (ys++[x]) b t g) 4 := by
        simp only [checking,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
          List.length_append,List.length_singleton,marks_succ]
        exact (del A s 6 (x:=zero) (xs:=marks g) rfl).andThen ((ins A r 3 zero).andThen
          ((del A u' 0 (x:=x) (xs:=xs) rfl).andThen (ins A v 2 x)))
      have a : Step A guardBody s 0 (checking xs (ys++[x]) b t g) 6 := by
        apply see (s:=s) (i:=6) (t:=5) (w:=zero::marks g) rfl
        apply see (s:=s) (t:=4) (i:=0) (w:=x::xs) rfl
        cases x <;> exact e
      obtain ⟨ps,rs,m,h1,h2,h3,h4⟩ := ih (ys++[x]) g
      simp only [List.append_assoc,List.singleton_append] at h1
      simp only [List.length_append,List.length_singleton] at h2
      refine ⟨ps,rs,m,h1,by omega,fun h => h3 (by rw [List.length_cons] at h; omega),?_⟩
      rw [show validCut (x::xs) (g+1) = validCut xs g by simp [validCut]]
      exact (a.more h4).weaken (by rw [List.length_cons]; omega)

def clip : Code :=
  select (cycle guardBody) (drain 3 6 ;;ₘ drain 2 0)
    (drain 3 6 ;;ₘ transmit ;;ₘ ask) (leave 0) (leave 0)
theorem marks_append (x y : Nat) : marks x ++ marks y = marks (x+y) := by
  induction x with
  | zero => simp
  | succ x ih => rw [marks_succ,List.cons_append,ih,Nat.succ_add,marks_succ]
theorem marks_rev (x : Nat) : (marks x).reverse = marks x := by simp [marks]
theorem marks_len (x : Nat) : (marks x).length = x := by simp [marks]
theorem clip_ok (x : W) : Step A clip (regs x b t g) (cut g A x).toNat
    (regs x b t g) (tax x b 0) := by
  obtain ⟨ps,rs,m,h1,h2,h3,h4⟩ := guard_ok A b t (spell x) [] g
  simp only [List.nil_append,List.length_nil,Nat.add_zero] at h1 h2
  let w := checking rs ps b t m
  let v := {w with d:=[],g:=marks g}
  have e : Step A (drain 3 6) w 0 v (3*ps.length+2) := by
    have z := drain_ok A w (i:=3) (j:=6) (by decide) (xs:=marks ps.length) rfl
    rw [marks_len,marks_rev,show w.get 6=marks m from rfl,marks_append,Nat.add_comm,← h2] at z
    exact z
  have sl := spell_length x
  have sp : (spell x).length = ps.length+rs.length := by rw [h1,List.length_append]
  by_cases ok : (spell x).length < g
  · have hr := h3 ok
    subst rs
    rw [List.append_nil] at h1
    subst ps
    have e1 := transmit_ok A b t g (spell x).reverse [] []
    rw [List.reverse_reverse,List.append_nil,List.nil_append,List.length_reverse] at e1
    have e2 := ask_ok A (emitting [] (spell x) (spell x).reverse b t g).data
    rw [show (emitting [] (spell x) (spell x).reverse b t g).data.query = writeQuery x from
      writeQuery_rev x,canonical_answer] at e2
    rw [validCut,if_pos ok] at h4
    rw [cut,if_pos (by omega : sz x ≤ g)]
    exact (h4.select (x:=drain 3 6 ;;ₘ drain 2 0) (a:=drain 3 6 ;;ₘ transmit ;;ₘ ask)
      (b:=leave 0) (w:=leave 0) (by decide) (e.andThen (e1.andThen e2))).weaken
      (by unfold tax; omega)
  · have e1 := restore A v 2 0 ps rs (by decide) rfl rfl
    rw [← h1] at e1
    rw [validCut,if_neg ok] at h4
    rw [cut,if_neg (by omega : ¬sz x ≤ g)]
    exact (h4.select (x:=drain 3 6 ;;ₘ drain 2 0) (a:=drain 3 6 ;;ₘ transmit ;;ₘ ask)
      (b:=leave 0) (w:=leave 0) (by decide) (e.andThen e1)).weaken
      (by unfold tax; omega)
end Cofinal.Tape.TM
