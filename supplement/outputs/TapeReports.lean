import TapeNest

/-! Reconstruct each eligible report from already established smaller
reports, with a fresh finite table for its nested oracle. No external
oracle is used in this part of the computation. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

def counterbit (e : W) (k L : Nat) (t : W) (i : Nat) (x : W) :=
  !(readTable (nestTable e k L t (i+2) (sz x)) x)
def computeReport (e : W) (k L : Nat) (t d : W) (i : Nat) (x : W) (j : Nat) :=
  let v := counterbit e k L t i x
  let w := entry d i
  if decide (mode d) then
    replayVM e k (u 0) t L false (pkt (r d) (p (u i) (p x (u v.toNat))) j)
  else
    let a := num (l (r (l w)))
    let r' := nestTable e k L t a (min L (rank d i x))
    let q := pkt (r (r w)) x (min L (task d i x j))
    decide (replayVM e k r' t L false q = v)

theorem eqBit {H J : Condition} (h : Decides H) (j : Decides J) :
    Decides (fun B x => decide (H B x = J B x)) := by
  convert h.bit.equalNum j.bit using 1
  funext B x; cases H B x <;> cases J B x <;> rfl
theorem computeReport_ok (e : W) (k : Nat) {L T D I X J : Fn} (hp : Realizes L)
    (ht : Realizes T) (hd : Realizes D) (hi : Realizes I) (hx : Realizes X) (hj : Realizes J) :
    Decides (fun B w => computeReport e k (num (L B w)) (T B w) (D B w)
      (num (I B w)) (X B w) (num (J B w))) := by
  have tower := nestTable_ok e k hp ht (hi.add (constant (u 2))) (sizeFn.comp hx)
  have v := (readTable_ok tower hx).neg
  have y := (numbered.comp hi).pair (hx.pair v.bit)
  have z := ((right.comp hd).pair y).pair (numbered.comp hj)
  have yes := replayVM_ok e k (constant (u 0)) ht hp (constDec false) z
  have w := hd.entryFn hi
  have a := left.comp (right.comp (left.comp w))
  have r' := nestTable_ok e k hp ht a (cap_rank hp hd hi hx)
  have q := ((right.comp (right.comp w)).pair hx).pair (cap_task hp hd hi hx hj)
  have no := eqBit (replayVM_ok e k r' ht hp (constDec false) q) v
  exact dec_ite (mode_test hd) yes no

theorem computeReport_eq {e t d x : W} {k L i j m : Nat} (he : Access e k)
    (hm : mass d i x j = m) (hle : m ≤ L) (hp : Pays L k m) (ht : Reports t m) :
    computeReport e k L t d i x j = reportBit d i x j := by
  unfold mass at hm
  have hx : sz x ≤ m := by omega
  have c : counterbit e k L t i x = !(col run (i+2) x) := by
    unfold counterbit col
    rw [nestTable_eq he hp ht _ _ _ hx]
  unfold computeReport reportBit
  simp only [c,report,decide_eq_true_eq]
  split
  · let v := !(col run (i+2) x)
    let y := p (u i) (p x (u v.toNat))
    let q := pkt (r d) y j
    have f : sz q ≤ 10*(m+1) := by
      have := bit_bound v; have := small d
      change sz (r d)+(i+2+(sz x+sz (u v.toNat)))+(j+2) ≤ _
      omega
    have g : time q ≤ m := by change j ≤ m; omega
    have hv := replayVM_eq he (u 0) t q (ht.accessible (u 0) g) (hp q f).2 false
    exact hv
  · have le := show task d i x j ≤ m by omega
    have r0 := show rank d i x ≤ m by omega
    rw [min_eq_right (le.trans hle),min_eq_right (r0.trans hle)]
    let w := entry d i
    let a := num (l (r (l w)))
    let s := nestTable e k L t a (rank d i x)
    let q := pkt (r (r w)) x (task d i x j)
    have hq : sz q ≤ 10*(m+1) := by
      have := small (entry d i); have := small (r (entry d i))
      change sz (r (r (entry d i)))+sz x+(task d i x j+2) ≤ _
      omega
    have hv := replayVM_eq he s t q (ht.accessible s (show time q ≤ m from le)) (hp q hq).2 false
    have eq : replayVM e k s t L false q =
        run (task d i x j) false (r (r w)) (nest run a (rank d i x)) x :=
      hv.trans (local_run _ _ _ fun y hy => nestTable_eq he hp ht a _ y (hy.trans le))
    exact congrArg (fun b => decide (b = !(col run (i+2) x))) eq

def reportLayer (e : W) (k L : Nat) (t : W) : Lang := fun q =>
  computeReport e k L t (l (l q)) (num (r (l q))) (l (r q)) (num (r (r q)))
def reportTable (e : W) (k L n : Nat) :=
  layers L (reportLayer e k L) n

theorem reportTable_ok (e : W) (k : Nat) {L N : Fn} (hp : Realizes L) (hn : Realizes N) :
    Realizes (fun B x => reportTable e k (num (L B x)) (num (N B x))) := by
  have a := left.comp right
  have b := right.comp right
  exact layers_ok (F:=fun B w => reportLayer e k (num (L B w))) hp hn
    (computeReport_ok e k (hp.comp (left.comp left)) (right.comp left)
      (left.comp a) (right.comp a) (left.comp b) (right.comp b))

theorem toll_lt (m : Nat) : m < toll m :=
  Nat.lt_add_of_pos_right (Nat.pow_pos (by decide : 0 < 2))
theorem report_induction {e : W} {k L g : Nat} (he : Access e k) (hg : g ≤ L)
    (pay : ∀ m, toll m ≤ g → Pays L k m) (n : Nat) :
    ∀ d i x j, mass d i x j < n → toll (mass d i x j) ≤ g →
      readTable (reportTable e k L n) (reportKey d i x j) = reportBit d i x j := by
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro d i x j a b
    let m := mass d i x j
    let t := reportTable e k L n
    have h1 : m ≤ n := Nat.le_of_lt_succ a
    have h2 := (toll_lt m).le.trans b
    have ok : Reports t m := by
      intro d' i' x' j' z
      exact ih _ _ _ _ (((toll_lt _).trans_le z).trans_le h1) (z.trans h2)
    have size : sz (reportKey d i x j) ≤ 10*(m+1) := by
      simp only [reportKey,sz,m,mass]; omega
    change readTable (growTable (reportLayer e k L t) L) (reportKey d i x j) = _
    rw [read_grown _ _ (pay m b _ size).1]
    exact computeReport_eq he rfl (h2.trans hg) (pay m b) ok

theorem reportTable_eq {e : W} {k L g : Nat} (he : Access e k) (hg : g ≤ L)
    (pay : ∀ m, toll m ≤ g → Pays L k m) : Reports (reportTable e k L g) g :=
  fun d i x j b => report_induction he hg pay g d i x j ((toll_lt _).trans_le b) b

#print axioms reportTable_eq
end Cofinal.Tape.TM.StackVM
