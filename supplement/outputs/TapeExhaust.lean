import TapeTabulate

/-! Deterministic evaluation of the compiled interpreter when the replay
is small enough. Enumerate all physical choice strings. The two oracle
ports are now ordinary finite words on the work tapes. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200

def ports (a r' : W) := separated (readTable a) (readTable r')
theorem ports_ok {a t x : Fn} (ha : Realizes a) (ht : Realizes t) (hx : Realizes x) :
    Decides (fun B w => ports (a B w) (t B w) (x B w)) := by
  have test := zeroQ.on (left.comp hx)
  have yes := readTable_ok ha (right.comp hx)
  have no := readTable_ok ht (right.comp hx)
  have q := Realizes.cond test yes.bit no.bit
  apply decide_u
  refine same_fn q ?_
  intro B w
  simp only [ports,separated,decide_eq_true_eq]
  split <;> rfl

def track (a t : W) (d : Bool) (i : Nat) (z : W) :=
  p (p a t) (p (u d.toNat) (p (u i) z))
def move (w : W) :=
  let a := l (l w)
  let t := r (l w)
  let d := modeV (l (r w))
  let i := num (l (r (r w)))
  let z := r (r (r w))
  if paired nilO z then track a t d (i/2)
    (universalStep (d && decide (i%2=1)) (ports a t) z)
  else w
theorem track_ok {a t i z : Fn} {d : Condition} (ha : Realizes a) (ht : Realizes t)
    (hd : Decides d) (hi : Realizes i) (hz : Realizes z) :
    Realizes (fun B w => track (a B w) (t B w) (d B w) (num (i B w)) (z B w)) :=
  (ha.pair ht).pair (hd.bit.pair ((numbered.comp hi).pair hz))
theorem move_ok : Realizes (fun _ w => move w) := by
  have ha := left.comp left
  have ht := right.comp left
  have hd := (left.comp right).numIs 1
  have hi := left.comp (right.comp right)
  have hz := right.comp (right.comp right)
  have arg := left.comp (right.comp (right.comp hz))
  have q := ports_ok ha ht arg
  have n (b : Bool) := locatedStep (w:=fun _ w => r (r (r w)))
    (B:=fun _ w => ports (l (l w)) (r (l w))) q hz b
  have f := Realizes.cond (hd.conj ((parity.comp hi).numIs 1)) (n true) (n false)
  have g := Realizes.cond (paired_ok.on hz) (track_ok ha ht hd (halves.comp hi) f) ident
  refine same_fn g ?_
  intro B w
  unfold move modeV
  simp only [show ∀ n, num (u n)=n from fun _ => rfl]
  rw [show paired B = paired nilO from rfl]
  cases (decide (num (l (r w)) = 1) && decide (num (l (r (r w)))%2=1)) <;> rfl

def endBit (w : W) := modeV (r (r (r w)))
def tryPath (a t : W) (d : Bool) (i : Nat) (z : W) (n b : Nat) :=
  endBit (boundedIter move b n (track a t d i z))
theorem upper {F : Bool → Fn} {B n : Nat} {d v : Bool} {A : Lang} {z : W}
    (p : Path F A d B n z v) : sz z ≤ B+3 := by
  cases p with
  | done n v => exact (bit_bound v).trans (Nat.le_add_left ..)
  | fork h _ _ => exact h.trans (Nat.le_add_right ..)

variable {a t z : W} {d v : Bool} {B n i b : Nat}
theorem track_next {x y : W} {v1 v2 : Bool}
    (h1 : Path universalStep (ports a t) d B n (universalStep false (ports a t) (p x y)) v1)
    (h2 : Path universalStep (ports a t) d B n (universalStep true (ports a t) (p x y)) v2)
    (hb : sz a+sz t+i+B+8 ≤ b) :
    tryPath a t d i (p x y) (n+1) b =
      tryPath a t d (i/2) (universalStep (d && decide (i%2=1)) (ports a t) (p x y)) n b := by
  have e : move (track a t d i (p x y)) =
      track a t d (i/2) (universalStep (d && decide (i%2=1)) (ports a t) (p x y)) := by
    have h : paired nilO (p x y) = true := decide_eq_true rfl
    simp only [move,track,l,r,h,if_true,modeV_u,num]
  unfold tryPath
  rw [bounded_succ,e]
  rw [e]
  have h : sz (universalStep (d && decide (i%2=1)) (ports a t) (p x y)) ≤ B+3 := by
    cases d && decide (i%2=1)
    · exact upper h1
    · exact upper h2
  have := bit_bound d
  change sz a+sz t+(sz (u d.toNat)+(i/2+2+sz _)) ≤ _
  omega
theorem track_end (v : Bool) (n b i : Nat) (a t : W) (d : Bool) :
    tryPath a t d i (u v.toNat) n b = v := by
  induction n with
  | zero => exact modeV_u v
  | succ n ih =>
    let q := track a t d i (u v.toNat)
    have h : move q=q := by cases v <;> rfl
    unfold tryPath boundedIter at *
    rw [times]
    have eq : safeStep move (p (u b) q) = p (u b) q := by
      unfold safeStep
      simp only [l,r,h,ite_self]
    rw [eq]; exact ih

theorem track_sound (h : Path universalStep (ports a t) d B n z v)
    (hb : sz a+sz t+i+B+8 ≤ b) (e : tryPath a t d i z n b=true) : v=true := by
  induction h generalizing i with
  | done n v => rwa [track_end] at e
  | @fork n x y u' v' _ h1 h2 ih1 ih2 =>
    rw [track_next h1 h2 hb] at e
    cases d with
    | false => exact (by simp [ih1 (i:=i/2) (by omega) e])
    | true =>
      cases p : decide (i%2=1)
      · rw [p] at e; simp [ih1 (i:=i/2) (by omega) e]
      · rw [p] at e; simp [ih2 (i:=i/2) (by omega) e]

theorem track_complete (h : Path universalStep (ports a t) d B n z v)
    (hb : sz a+sz t+2^n+B+8 ≤ b) (e : v=true) :
    ∃ i < 2^n, tryPath a t d i z n b=true := by
  induction h with
  | done n v => exact ⟨0,Nat.pow_pos (by decide), (track_end ..).trans e⟩
  | @fork n x y u' v' _ h1 h2 ih1 ih2 =>
    rw [Nat.pow_succ] at hb ⊢
    simp only [Bool.or_eq_true,Bool.and_eq_true] at e
    rcases e with e|⟨rfl,e⟩
    · obtain ⟨j,lt,f⟩ := ih1 (by omega) e
      refine ⟨2*j,by omega,?_⟩
      rw [track_next h1 h2 (by omega),show 2*j%2=0 by omega,show 2*j/2=j by omega]
      simpa using f
    · obtain ⟨j,lt,f⟩ := ih2 (by omega) e
      refine ⟨2*j+1,by omega,?_⟩
      rw [track_next h1 h2 (by omega),show (2*j+1)%2=1 by omega,show (2*j+1)/2=j by omega]
      exact f


def anyTo (n : Nat) (P : Nat → Bool) := decide (∃ i < n+1, P i=true)
theorem anyTo_ok {N : Fn} {P : Lang → W → Nat → Bool} (hN : Realizes N)
    (hP : Decides (fun B w => P B (l w) (num (r w)))) :
    Decides (fun B w => anyTo (num (N B w)) (P B w)) :=
  search_ok hP hN

def runAll (a t : W) (d : Bool) (q : W) (cap : Nat) :=
  anyTo cap (fun i => tryPath a t d i (initial nilO q) (time q+1) (sz a+sz t+cap+sz q^12+8))

theorem runAll_ok {a t q cap : Fn} {d : Condition} (ha : Realizes a) (ht : Realizes t)
    (hd : Decides d) (hq : Realizes q) (hp : Realizes cap) :
    Decides (fun B w => runAll (a B w) (t B w) (d B w) (q B w) (num (cap B w))) := by
  have bd := ((((sizeFn.comp ha).add (sizeFn.comp ht)).add hp).add ((powerSize 12).comp hq)).add (constant (u 8))
  have init := track_ok (ha.comp left) (ht.comp left) (hd.on left) right (initial_ok.comp (hq.comp left))
  have n := incr.comp (right.comp (hq.comp left))
  have path := boundedIter_ok move_ok (bd.comp left) n init
  unfold runAll
  apply anyTo_ok hp
  exact (right.comp (right.comp (right.comp path))).numIs 1

theorem runAll_eq (a t q : W) (d : Bool) (p : Nat) (h : 2^(time q+1) ≤ p) :
    runAll a t d q p = boundedTable (ports a t) d q := by
  have v : Path universalStep (ports a t) d (sz q^12) (time q+1)
      (initial nilO q) (boundedTable (ports a t) d q) :=
    universal_path _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.le_refl _)
      (packet_footprint q).1 (Nat.lt_succ_self _)
  apply Bool.eq_iff_iff.mpr
  simp only [runAll,anyTo,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,e⟩
    exact track_sound v (by omega) e
  · intro e
    obtain ⟨j,hj,a⟩ := track_complete v (b:=sz a+sz t+p+sz q^12+8) (by omega) e
    exact ⟨j,by omega,a⟩

def replayVM (e : W) (k : Nat) (a t : W) (p : Nat) (d : Bool) (x : W) :=
  runAll a t d (pkt e x (sz x^k)) p
theorem replayVM_ok (e : W) (k : Nat) {a t cap x : Fn} {d : Condition}
    (ha : Realizes a) (ht : Realizes t) (hp : Realizes cap) (hd : Decides d) (hx : Realizes x) :
    Decides (fun B w => replayVM e k (a B w) (t B w) (num (cap B w)) (d B w) (x B w)) :=
  runAll_ok ha ht hd ((request_ok e k).comp hx) hp

theorem replayVM_eq {e : W} {k p : Nat} (he : Access e k) (a t : W) (x : W)
    (h : Enough (ports a t) (time x)) (hp : 2^(sz x^k+1) ≤ p) (d : Bool) :
    replayVM e k a t p d x = run (time x) d (l (l x)) (readTable a) (r (l x)) := by
  unfold replayVM
  rw [runAll_eq _ _ _ _ _ hp]
  exact he _ d x h

#print axioms replayVM_eq
end Cofinal.Tape.TM.StackVM
