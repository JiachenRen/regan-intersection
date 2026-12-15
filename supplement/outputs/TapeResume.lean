import TapeReturn

/-! A suspended raw transition occupies one frame. Its oracle answer is
consumed before the physical choice, which is masked for a supplier. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def arg (z : W) := l (r (r z))
def opcode (z : W) := num (l (fetch (num (r (l (r z)))) (l (l z))))
def needs (g : Nat) (z : W) :=
  (!(decide (num (l (l (r z)))=0)) && decide (opcode z = 8)) && decide (sz (arg z) ≤ g)
def adapt (m : Bool) (o : W) (g : Nat) (k z : W) :=
  let j := p (frame m o g z) k
  if paired nilO z then
    if needs g z then ask o (arg z) j else ret j false
  else ret k (modeV z)
def returned (i : Bool) (v f k : W) :=
  let m := modeV (l (l f))
  let o := r (l f)
  let g := num (l (r f))
  let z := r (r f)
  adapt m o g k (universalStep (m && i) (fun _ => modeV v) z)
theorem needs_ok {g z : Fn} (hg : Realizes g) (hz : Realizes z) :
    Decides (fun A w => needs (num (g A w)) (z A w)) := by
  have a := left.comp (right.comp (right.comp hz))
  have t := left.comp (right.comp hz)
  have op := left.comp (fetch_ok.comp ((right.comp t).pair (left.comp (left.comp hz))))
  exact ((left.comp t).numIs 0).neg.conj (op.numIs 8) |>.conj ((sizeFn.comp a).lessEq hg)

theorem adapt_ok {m : Condition} {o g k z : Fn} (hm : Decides m) (ho : Realizes o)
    (hg : Realizes g) (hk : Realizes k) (hz : Realizes z) :
    Realizes (fun A w => adapt (m A w) (o A w) (num (g A w)) (k A w) (z A w)) := by
  have j := (frame_ok hm ho hg hz).pair hk
  have a := left.comp (right.comp (right.comp hz))
  exact Realizes.cond (paired_ok.on hz)
    (Realizes.cond (needs_ok hg hz) (ask_ok ho a j) (ret_ok j (constDec false)))
    (ret_ok hk (hz.numIs 1))

theorem returned_ok {v f k : Fn} (i : Bool) (hv : Realizes v) (hf : Realizes f)
    (hk : Realizes k) :
    Realizes (fun A w => returned i (v A w) (f A w) (k A w)) := by
  have hm := (left.comp (left.comp hf)).numIs 1
  have hz := right.comp (right.comp hf)
  have t (b) := locatedStep (w:=fun A w => r (r (f A w))) (B:=fun A w _ => modeV (v A w))
    (hv.numIs 1) hz b
  have h := Realizes.cond (hm.conj (constDec i)) (t true) (t false)
  have p := adapt_ok hm (right.comp (left.comp hf)) (left.comp (right.comp hf)) hk h
  convert p using 1
  funext A w
  unfold returned
  generalize (l (l (f A w))) = a
  unfold modeV
  cases decide (num a=1) <;> cases i <;> rfl

def resumed (w : World) :=
  ∀ i v f k, w.F i w.A (p (u 2) (p v (p f k))) = returned i v f k
def response (A : Lang) (g : Nat) (z : W) := needs g z && A (arg z)

theorem answer_eq (A : Lang) (g : Nat) (z : W) (i : Bool) :
    universalStep i (fun _ => response A g z) z = universalStep i (cut g A) z := by
  unfold universalStep
  dsimp only
  split
  · rfl
  · rename_i ht
    simp only [decide_eq_true_eq] at ht
    by_cases e : opcode z = 8
    · have h : response A g z = cut g A (arg z) := by
        by_cases a : sz (arg z) ≤ g <;> simp [response,needs,e,ht,cut,a]
      unfold dispatch
      simp only [cut, h, arg]
    · unfold opcode at e
      unfold dispatch
      simp only [decide_eq_true_eq,if_neg e]

variable {w : World} {g D t : Nat} {k o z : W} {A : Lang} {m b : Bool}
theorem adapted_path (hf : resumed w) (hh : Host w g D o A) (hg : g ≤ w.N)
    (h : Path universalStep (cut g A) (w.d && m) (dataLimit w.N) t z b)
    (r0 : Room w k (t*(D+1))) :
    Returns w k m (t*(D+1)) (adapt m o g k z) b := by
  induction h with
  | done t v =>
    have h : adapt m o g k (u v.toNat) = ret k v := by cases v <;> rfl
    rw [h]; exact immediate
  | @fork n x y v1 v2 hs _ _ ih1 ih2 =>
    rw [Nat.succ_mul] at r0 ⊢
    let f := frame m o g (p x y)
    let j := p f k
    have sf : sz f + 8 ≤ allowance w.N := by
      have := hh.width
      have := bit_bound m
      change sz (u m.toNat)+sz o+(g+2+sz (p x y))+8 ≤ _
      unfold allowance; omega
    let T := n*(D+1)
    have rr : Room w k T := r0.less (Nat.le_add_right ..)
    have one : Returns w k m T (adapt m o g k (universalStep false (cut g A) (p x y))) v1 :=
      ih1 rr
    have two' : Returns w k m T (adapt m o g k (universalStep true (cut g A) (p x y))) v2 :=
      ih2 rr
    let q := fun a => if a = true then v2 else v1
    let v := response A g (p x y)
    have next : Returns w k m (T+1) (ret j v) (v1 || (w.d && m) && v2) := by
      rw [ret_pair]
      apply branchStep (f:=q)
      · apply Room.here (t:=T+D) (k:=k) (by dsimp only [T]; rw [Nat.add_assoc]; exact r0)
        have := bit_bound v
        change 4+(sz (u v.toNat)+(sz f+sz k)) ≤ _
        omega
      · intro i
        rw [hf]
        change Returns w k m T (adapt (modeV (u m.toNat)) o g k
          (universalStep (modeV (u m.toNat) && i) (fun _ => modeV (u v.toNat)) (p x y))) _
        rw [modeV_u,modeV_u,show v=response A g (p x y) from rfl,answer_eq]
        cases (m && i)
        · exact one
        · exact two'
    have start : adapt m o g k (p x y) =
        if needs g (p x y) then ask o (arg (p x y)) j else ret j false :=
      if_pos (decide_eq_true rfl)
    rw [start]; split
    · rename_i h
      have le : sz (arg (p x y)) ≤ g := by
        have hv := h
        simp only [needs,Bool.and_eq_true,decide_eq_true_eq] at hv; exact hv.2
      have a := hh.query _ j le ((r0.less (by omega : D+1 ≤ _)).push (by omega : sz f ≤ _))
      have r : v=A (arg (p x y)) := by simp [v,response,h]
      rw [r] at next
      exact (a.thenDo next).extend (by dsimp only [T]; omega)
    · rename_i h
      have r : v=false := by simp [v,response,h]
      rw [r] at next
      exact next.extend (by dsimp only [T]; omega)


theorem table_path (hf : resumed w) (hh : Host w g D o A) (hg : g ≤ w.N)
    (e x : W) (he : sz e ≤ w.N) (hx : sz x ≤ w.N)
    (r0 : Room w k (charge g D)) :
    Returns w k m ((g+1)*(D+1)) (adapt m o g k (initial nilO (pkt e x g)))
      (table g (w.d && m) e A x) := by
  have hs : footprint e g g x (u 0) ≤ dataLimit w.N := by
    have q := (packet_footprint (pkt e x g)).1
    exact q.trans (Nat.pow_le_pow_left (by simp only [pkt,sz];omega) _)
  have h := universal_path (cut g A) (w.d && m) e g g 0 x (u 0)
    (dataLimit w.N) (g+1) (Nat.zero_le _) (Nat.le_refl _) hs (Nat.lt_succ_self _)
  have c : cut g (cut g A) = cut g A := by funext y; simp [cut]
  rw [c] at h
  exact adapted_path hf hh hg h (r0.less (Nat.mul_le_mul_left _ (by omega : D+1 ≤ D+4)))

#print axioms table_path
end Cofinal.Tape.TM.StackVM
