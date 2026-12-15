import TapeShapes

/-! One finite transition function for all programs. The two physical
branches implement choice. A program counter of zero enters a fresh
call, one invokes the current oracle and two resumes a suspension. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

def act (B : Lang) (bit m : Bool) (o : W) (g : Nat) (c x K : W) (tag : Nat) : W :=
  let a := l (r c)
  let b := r (r c)
  let e := l a
  let i := num (r a)
  let z := l b
  let j := num (r b)
  if decide (tag=1) then gated o g x K else
  if decide (tag=2) then goTo false o g (sz x^num b) a x K else
  if decide (tag=3) then doJoin m o g x e i z (l (r b)) (num (r (r b))) K else
  if decide (tag=4) then doCall (m && bit) o g x K else
  if decide (tag=5) then doPacket o g x e i z j K else
  if decide (tag=6) then gated o g (pad (num (r c)) x) K else
  if decide (tag=7) then doReply (m && bit) o g x a (num b) K else
  if decide (tag=8) then doIndex B o g e i b x K else
  if decide (tag=9) then
    if decide (sz x<num z) then ret K (lookup x (r b))
    else goTo m o g (cost (l (r a)) (num (r (r a))) (sz x)) e x K
  else if decide (tag=10) then goTo m (u 1) g (sz x^num b) a x K
  else adapt m o g K (initial nilO (pkt c x g))

theorem act_ok {m : Condition} {o g c x K : Fn} (bit : Bool) (hm : Decides m)
    (ho : Realizes o) (hg : Realizes g) (hc : Realizes c) (hx : Realizes x) (hK : Realizes K) :
    Realizes (fun B w => act B bit (m B w) (o B w) (num (g B w)) (c B w) (x B w) (K B w)
      (classify (c B w))) := by
  have hd := right.comp hc
  have ha := left.comp hd
  have hb := right.comp hd
  have he := left.comp ha
  have hi := right.comp ha
  have hz := left.comp hb
  have hj := right.comp hb
  have hbit := hm.conj (constDec bit)
  have hp := (sizeFn.comp hx).capPow hg hb
  have hcost := hg.capCost (sizeFn.comp hx) (left.comp hi) (right.comp hi)
  have h9 := Realizes.cond ((sizeFn.comp hx).lt hz)
    (ret_ok hK (literal_ok.on (hx.pair hj))) (goTo_ok hm ho hg hcost he hx hK)
  have h0 := adapt_ok hm ho hg hK (initial_ok.comp ((hc.pair hx).pair (numbered.comp hg)))
  have tag := classify_ok.comp hc
  have f :=
    Realizes.cond (tag.numIs 1) (gated_ok ho hg hx hK) <|
    Realizes.cond (tag.numIs 2) (goTo_ok (constDec false) ho hg hp ha hx hK) <|
    Realizes.cond (tag.numIs 3) (doJoin_ok hm ho hg hx he hi hz (left.comp hj) (right.comp hj) hK) <|
    Realizes.cond (tag.numIs 4) (doCall_ok hbit ho hg hx hK) <|
    Realizes.cond (tag.numIs 5) (doPacket_ok ho hg hx he hi hz hj hK) <|
    Realizes.cond (tag.numIs 6) (padGate_ok ho hg hx hd hK) <|
    Realizes.cond (tag.numIs 7) (doReply_ok hbit ho hg hx ha hb hK) <|
    Realizes.cond (tag.numIs 8) (doIndex_ok ho hg he hi hb hx hK) <|
    Realizes.cond (tag.numIs 9) h9 <|
    Realizes.cond (tag.numIs 10) (goTo_ok hm (constant (u 1)) hg hp ha hx hK) h0
  refine same_fn f ?_
  intro B w
  unfold act
  simp only [show ∀ n, num (u n)=n from fun _ => rfl]
  rfl

def advance (bit : Bool) : Fn := fun B w =>
  let t := num (l w)
  let f := l (r w)
  let K := r (r w)
  let v := r f
  let c := l (l v)
  if decide (t=1) then serveOne B (l f) (r f) K else
  if decide (t=2) then returned bit f (l K) (r K) else
  act B bit (modeV (l (l f))) (r (l f)) (time v) c (r (l v)) K (classify c)
theorem advance_ok (bit : Bool) : Realizes (advance bit) := by
  have f := left.comp right
  have k := right.comp right
  have v := right.comp f
  have c := left.comp (left.comp v)
  have step := act_ok bit ((left.comp (left.comp f)).numIs 1) (right.comp (left.comp f))
    (right.comp v) c (right.comp (left.comp v)) k
  have h := Realizes.cond (left.numIs 1) (serveOne_ok (left.comp f) v k)
    (Realizes.cond (left.numIs 2) (returned_ok bit f (left.comp k) (right.comp k)) step)
  exact h
theorem advance_enter (B : Lang) (i m : Bool) (o : W) (g : Nat) (c x K : W) :
    advance i B (enter m o g c x K) = act B i m o g c x K (classify c) := by
  change act B i (modeV (u m.toNat)) o g c x K (classify c) = _
  rw [modeV_u]
theorem advance_serves {w : World} (h : w.F=advance) : serves w := by
  intro i o y k; rw [h]; rfl
theorem advance_resumed {w : World} (h : w.F=advance) : resumed w := by
  intro i v f k; rw [h]; rfl
#print axioms advance_ok
end Cofinal.Tape.TM.StackVM
