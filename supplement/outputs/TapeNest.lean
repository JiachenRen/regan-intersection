import TapeExhaust

/-! Iterated finite tables overwrite the preceding layer after computing
the next one. Each layer has the same storage bound. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def layers (p : Nat) (F : W → Lang) : Nat → W
  | 0 => u 0
  | n+1 => growTable (F (layers p F n)) p
theorem layers_size (p : Nat) (F : W → Lang) (n : Nat) : sz (layers p F n) ≤ volume p := by
  cases n with
  | zero => exact Nat.le_add_left ..
  | succ n => exact growTable_sz ..

theorem layers_ok {F : Lang → W → W → Lang} {P N : Fn} (hp : Realizes P) (hn : Realizes N)
    (hf : Decides (fun B w => F B (l (l w)) (r (l w)) (r w))) :
    Realizes (fun B x => layers (num (P B x)) (F B x) (num (N B x))) := by
  have tag := (left.comp left).pair (right.comp (right.comp left))
  have g := tabulate (hf.on (tag.pair right)) (hp.comp left)
  apply fold_ok (fun B x i => layers (num (P B x)) (F B x) i)
    hn (volume_ok hp) (constant (u 0)) g
  · intros;rfl
  · intros;rfl
  · intros; exact layers_size ..

def Pays (p k m : Nat) := ∀ q, sz q ≤ 10*(m+1) → 4^sz q ≤ p ∧ 2^(sz q^k+1) ≤ p
def Reports (t : W) (m : Nat) := Enough (ports (u 0) t) m
theorem Reports.accessible {t : W} {m n : Nat} (h : Reports t m) (a : W) (l : n ≤ m) :
    Enough (ports a t) n :=
  h.down l

def jumpBit (e : W) (k : Nat) (p : Nat) (t : W) (a : Nat) (r' x : W) :=
  if decide (a=0) then replayVM e k r' t p true x else
  if decide (valid a x) then replayVM e k r' t p true (l x) else false
def nestTable (e : W) (k : Nat) (p : Nat) (t : W) (a n : Nat) :=
  layers p (jumpBit e k p t a) n

theorem dec_ite {H P Q : Condition} (h : Decides H) (p : Decides P) (q : Decides Q) :
    Decides (fun B x => if H B x then P B x else Q B x) := by
  apply decide_u
  refine same_fn (Realizes.cond h p.bit q.bit) ?_
  intro B x; split <;> rfl

theorem jumpBit_ok (e : W) (k : Nat) {P T A R X : Fn} (hp : Realizes P) (ht : Realizes T)
    (ha : Realizes A) (hr : Realizes R) (hx : Realizes X) :
    Decides (fun B w => jumpBit e k (num (P B w)) (T B w) (num (A B w)) (R B w) (X B w)) :=
  dec_ite (ha.numIs 0) (replayVM_ok e k hr ht hp (constDec true) hx)
    (dec_ite (valid_ok ha hx) (replayVM_ok e k hr ht hp (constDec true) (left.comp hx))
      (constDec false))
theorem nestTable_ok (e : W) (k : Nat) {P T A N : Fn} (hp : Realizes P) (ht : Realizes T)
    (ha : Realizes A) (hn : Realizes N) :
    Realizes (fun B w => nestTable e k (num (P B w)) (T B w) (num (A B w)) (num (N B w))) := by
  have i := left.comp left
  exact layers_ok (F:=fun B w => jumpBit e k (num (P B w)) (T B w) (num (A B w)))
    hp hn (jumpBit_ok _ _ (hp.comp i) (ht.comp i) (ha.comp i) (right.comp left) right)

theorem time_small (x : W) : time x ≤ sz x := by
  have := small x;have := small (r x); unfold time; omega
theorem nestTable_eq {e t : W} {k p m : Nat} (he : Access e k)
    (hp : Pays p k m) (ht : Reports t m) (a n : Nat) :
    ∀ x, sz x ≤ m → readTable (nestTable e k p t a n) x = nest run a n x := by
  induction n with
  | zero => intros;rfl
  | succ n ih =>
    intro x hx
    let r' := nestTable e k p t a n
    have sub (z : W) (hz : sz z ≤ m) :
        replayVM e k r' t p true z = K0 run (nest run a n) z := by
      have le := (time_small z).trans hz
      rw [replayVM_eq he _ _ _ (ht.accessible _ le) (hp z (by omega)).2]
      exact local_run _ _ _ (fun y hy => ih y (hy.trans le))
    change readTable (growTable (jumpBit e k p t a r') p) x = Cofinal.jump run a (nest run a n) x
    rw [read_grown _ x (hp x (by omega)).1]
    simp only [jumpBit,Cofinal.jump,decide_eq_true_eq]
    split
    · exact sub x hx
    split
    · exact sub _ ((small x).1.trans hx)
    · rfl

#print axioms nestTable_eq
end Cofinal.Tape.TM.StackVM
