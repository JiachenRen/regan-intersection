import TapeReserved

/-! Calls enabled in existential mode. The first choice implements the
mode guard. A deterministic caller follows the rejecting edge. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false
set_option maxHeartbeats 1600000

def switched (b : Bool) : Fn := fun A w =>
  if decide (l w = u 0) then retain (u 0) (universalStep b A (r w)) else
  if b then retain (u 0) (r w) else u 0
theorem switched_ok (b : Bool) : Realizes (switched b) := by
  have hh := retain_ok (constant (u 0)) ((universalStep_ok b).comp right)
  have h := Realizes.cond (zeroQ.on left) hh
    (Realizes.cond (constDec b) (retain_ok (constant (u 0)) right) (constant (u 0)))
  exact h
theorem kept {A : Lang} {d b : Bool} {B t : Nat} {z : W}
    (q : Path universalStep A d B t z b) :
    Path switched A d (2+B) t (retain (u 0) z) b := by
  induction q with
  | done n v => exact .done n v
  | fork h _ _ ih1 ih2 =>
    rw [retain_pair]
    exact .fork (Nat.add_le_add_left h _) ih1 ih2
def beginCall (I : Fn) : Fn := fun A x => p (u 1) (initial A (I A x))

theorem enabled_packet {I : Fn} (hi : Realizes I) :
    TapeUniform (fun A d x => d && boundedTable A d (I A x)) := by
  obtain ⟨k,hk⟩ := hi.size_bound
  have hv : Realizes (beginCall I) := (constant (u 1)).pair (initial_ok.comp hi)
  let m := 3+k*12+1
  have hh (A : Lang) (d : Bool) (x : W) :
      Path switched A d (sz x^m) (sz x^m)
        (beginCall I A x) (d && boundedTable A d (I A x)) := by
    let w := I A x
    let B := sz w^12
    have c : 3+B ≤ sz x^m := sum_pow (two x) (const_pow (two x) 3) (iter_pow (hk A x))
    have h : sz (initial A w) ≤ B := by
      have p := (packet_footprint w).1
      unfold footprint at p; simp only [sz] at p
      change sz (l (l w))+(time w+2)+(time w+2+(0+2)+(sz (r (l w))+2)) ≤ B
      dsimp only [B]
      omega
    have w0 : sz (p (u 1) (initial A w)) ≤ sz x^m := Nat.add_le_add_left h 3 |>.trans c
    have step := kept (packet_path A d w)
    have w1 := (Path.fork (F:=switched) (A:=A) (d:=d) (v:=false)
      (w:=boundedTable A d w) (t:=B) w0 (.done B false) (step.increase (by omega) (Nat.le_refl _)))
    rw [Bool.false_or] at w1
    exact w1.increase (Nat.le_refl _) (by omega)
  obtain ⟨M,j,h⟩ := controller (F:=switched)
    (L:=fun A d x => d && boundedTable A d (I A x)) hv switched_ok m hh
  exact ⟨8,M,j,h⟩
theorem enabled {F : Lang → Bool → Lang} (h : TapeUniform F) :
    TapeUniform (fun A d x => d && F A d x) := by
  obtain ⟨e,k,he⟩ := (uniform_equivalence F).mpr h
  convert enabled_packet (request_ok e k) using 1
  funext A d x; rw [← he]; rfl

def firstCode (x : W) := l (l x)
def baseK (D : Lang) (x : W) := boundedTable D true x
theorem baseK_eq {x : W} (h : fallback (firstCode x) = true) (A : Lang) :
    baseK A x = K A x :=
  (fallback_eq (firstCode x) h A true (time x) (r (l x))).symm

def boundedCall (A : Lang) (d : Bool) (w : W) :=
  d && (if decide (time (r w) < num (l w)) then boundedTable A d (r w) else false)
theorem universal_call : TapeUniform boundedCall := by
  have h := packetClosure ident queryQ
  have c := (right.comp right).lt left
  exact enabled (uniformGuard (F:=boundedTable) h right c queryQ)
theorem call_agrees (A : Lang) (d : Bool) (w : W) (v : W)
    (h : fallback (firstCode (r w)) = true) :
    boundedCall A d w = run (num (l w)) d (p (u 4) v) A (r w) := by
  cases d with
  | false => rfl
  | true =>
    let g := num (l w)
    let x := r w
    change (true && (if decide (time x<g) then baseK A x else false)) =
      if true && decide (time x<g) then K0 (levels g) (cut g A) x else false
    simp only [Bool.true_and,decide_eq_true_eq]
    split
    · rename_i q; rw [baseK_eq h]; exact (trim q true _ A _).symm
    · rfl


-- Decide the validity of a dynamic padding exponent without expanding
-- a purported padding that is longer than the input itself.
def paddingTest (a : Nat) (w : W) :=
  (paired nilO w && !(paired nilO (r w))) &&
    decide (min (sz w) ((time (l w)+2)^a) = time w)
theorem paddingTest_iff (a : Nat) (w : W) : paddingTest a w = true ↔ valid a w := by
  have lt : time w < sz w := by unfold time; have := small w; have := small (r w); omega
  have t : time (l w) < sz w := by
    unfold time; have := small w; have := small (l w); have := small (r (l w)); omega
  unfold paddingTest
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  have h : min (sz w) ((time (l w)+2)^a)=time w ↔ (time (l w)+2)^a=time w := by omega
  rw [h]
  cases w with
  | u n => simp [paired,valid,pad]
  | p x y =>
    cases y with
    | u n => simp [paired,valid,pad,Cofinal.l,Cofinal.r,time,num,eq_comm]; exact fun _ => t
    | p y z => simp [paired,valid,pad,Cofinal.l,Cofinal.r]
theorem valid_ok {a w : Fn} (ha : Realizes a) (hw : Realizes w) :
    Decides (fun A x => decide (valid (num (a A x)) (w A x))) := by
  have h1 := (paired_ok.on hw).conj (paired_ok.on (right.comp hw)).neg
  have base := (right.comp (left.comp hw)).add (constant (u 2))
  have h2 := (base.capPow (sizeFn.comp hw) ha).equalNum (right.comp hw)
  have h3 := h1.conj h2
  convert h3 using 1
  funext A x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact (paddingTest_iff (num (a A x)) (w A x)).symm

def paramS (w : W) := l (l (r w))
def paramN (w : W) := num (r (l (r w)))
def paramW (w : W) := r (r w)
def paramZ (w : W) := l (paramW w)
def canPay (k : Nat) (w : W) :=
  valid (paramN w) (paramW w) ∧
    (time (paramZ w)+1)*(interval (time (paramZ w)) k+1)<num (l w)
instance (k : Nat) (w : W) : Decidable (canPay k w) := by unfold canPay; infer_instance
theorem canPay_ok (k : Nat) : Decides (fun _ w => decide (canPay k w)) := by
  have a := right.comp (left.comp right)
  have v := right.comp right
  have h := valid_ok a v
  have i := right.comp (left.comp v)
  have q := (i.add (constant (u 2))).pow (8*(k+1))
  have t := ((incr.comp i).mul (incr.comp q)).lt left
  have u' := h.conj t
  convert u' using 1
  funext _ w; apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.and_eq_true]; rfl
theorem variable_child {e a x : Fn} (he : Realizes e) (ha : Realizes a) (hx : Realizes x) :
    Realizes (fun A w => child (e A w) (num (a A w)) (x A w)) := by
  have v := he.pair ((he.pair (numbered.comp ha)).pair hx)
  exact v.pair ((powerSize 4).comp hx)
def serve (S : W) (k : Nat) : Family := fun A w => reply run S k A (paramS w) (paramN w)
theorem serve_ok {S : W} (hS : Fragment false S) (k : Nat) : Parametric (serve S k) := by
  have e := left.comp (left.comp (right.comp left))
  have a := right.comp (left.comp (right.comp left))
  have y := right
  have cond := (a.lessEq (sizeFn.comp y)).conj ((sizeFn.comp e).lessEq a)
  have q := variable_child e a y
  have program := (fragment_clocked S hS).det q ((powerSize k).comp q)
  have c := cond.conj program
  unfold Parametric
  convert c using 1
  funext A w
  let i := paramN (l w)
  let e := paramS (l w)
  let z := r w
  let v := child e i z
  change (if i≤sz z ∧ sz e≤i then run (sz v^k) false S A v else false) =
    ((decide (i≤sz z) && decide (sz e≤i)) && run (sz v^k) false S A v)
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  split <;> rename_i h <;> simp [h]

def wrapCall (S : W) (k : Nat) (A : Lang) (d : Bool) (w : W) :=
  d && (if decide (canPay k w) then boundedTable (serve S k A w) d (paramZ w) else false)
theorem wrap_call {S : W} (k : Nat) (hS : Fragment false S) : TapeUniform (wrapCall S k) := by
  have x := left.comp (right.comp right)
  have t := ambientPacket x (serve_ok hS k)
  have s := if_uniform (canPay_ok k) t (run_decider (constDec false))
  exact enabled s


theorem wrap_exact (A : Lang) (S : W) (k : Nat) (w : W) (hp : canPay k w) :
    run (num (l w)) true (wrap S k) A (r w) = K (serve S k A w) (paramZ w) := by
  let g := num (l w)
  let n := paramN w
  let e := paramS w
  let z := paramZ w
  let t := time z
  let m := interval t k
  have h : (t+1)*(m+1)<g := hp.2
  have ht := (prodgt t m).1.trans h
  have hm := (prodgt t m).2.trans h
  change (if true ∧ valid n (paramW w) ∧ (t+1)*(m+1)<g then
      K0 (levels g) (reply (levels g) S k (cut g A) e n) z else false) =
    K0 run (reply run S k A e n) z
  rw [if_pos ⟨rfl,hp.1,h⟩]
  unfold K0
  rw [lower ht]
  apply local_run
  intro y hy
  unfold reply; split
  · rename_i h
    exact trim ((replyFit h.2 h.1 hy).trans_lt hm) _ _ _ _
  · rfl
theorem wrap_agrees (A : Lang) (d : Bool) (w S : W) (k : Nat)
    (h : fallback (firstCode (paramZ w)) = true) :
    wrapCall S k A d w = run (num (l w)) d (wrap S k) A (r w) := by
  cases d with
  | false => rfl
  | true =>
    by_cases e : canPay k w
    · unfold wrapCall
      rw [if_pos (decide_eq_true e),Bool.true_and,wrap_exact A S k w e]
      exact baseK_eq h _
    · unfold wrapCall
      rw [if_neg (by simp [e]),Bool.and_false]
      let g := num (l w)
      change false = if true ∧ canPay k w then K0 (levels g)
        (reply (levels g) S k (cut g A) (paramS w) (paramN w)) (paramZ w) else false
      exact (if_neg (fun h => e h.2)).symm

theorem tag4_program :
    ∃ (n : Nat) (M : Machine n) (k : Nat), ∀ A d w v, fallback (firstCode (r w)) = true →
      eval M A d (sz w^k) (start n w) = some (run (num (l w)) d (p (u 4) v) A (r w)) := by
  obtain ⟨n,M,k,h⟩ := universal_call
  exact ⟨n,M,k,fun A d w v c => (h A d w).trans (congrArg some (call_agrees A d w v c))⟩
theorem tag7_program (S : W) (k : Nat) (hS : Fragment false S) :
    ∃ (n : Nat) (M : Machine n) (j : Nat), ∀ A d w, fallback (firstCode (paramZ w)) = true →
      eval M A d (sz w^j) (start n w) = some (run (num (l w)) d (wrap S k) A (r w)) := by
  obtain ⟨n,M,j,h⟩ := wrap_call k hS
  exact ⟨n,M,j,fun A d w c => (h A d w).trans (congrArg some (wrap_agrees A d w S k c))⟩
#print axioms tag4_program
#print axioms tag7_program
end Cofinal.Tape.TM
