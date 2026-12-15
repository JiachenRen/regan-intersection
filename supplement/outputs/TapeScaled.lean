import TapeEnvironment

/-! General clock scales. A prospective charge is capped at the caller's
clock *before* the child is invoked. A child whose answer matters always
receives exactly the requested fuel. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {e z : W} {allow : Bool}
theorem clocked_exceptions (he : Clocked allow e) (s : W) (j b : Nat) (t : W) :
    Clocked allow (p (u 9) (p (p e (p s (u j))) (p (u b) t))) := by
  have szx := sizeFn.comp right
  have p1 := szx.lt (constant (u b))
  have g := cappedCost szx left s j
  have c := costGuard szx left s j
  have a := uniformGuard he (g.pair right) c queryQ
  have w := if_uniform p1 (run_decider ((exceptions t).on right)) a
  unfold Clocked
  convert w using 1
  funext A d x
  let y := r x
  let n := num (l x)
  let m := cost s j (sz y)
  change (if sz y<b then lookup y t else if m<n then levels n m (modeBit allow d) e (cut n A) y else false) =
    if decide (sz y<b) then lookup y t else if decide (m<n) then run (min n m) (modeBit allow d) e A y else false
  simp only [decide_eq_true_eq]; split
  · rfl
  · split
    · rename_i h; rw [min_eq_right h.le]; exact trim h (modeBit allow d) e A y
    · rfl

def provider (z s : W) (j : Nat) : Family := fun A x y =>
  run (min (num (l x)) (cost s j (sz y))) false z A y
theorem provider_ok (hz : Clocked false z) (s : W) (j : Nat) : Parametric (provider z s j) :=
  hz.det right (cappedCost (sizeFn.comp right) (left.comp left) s j)
theorem product_cut (t b g : Nat) :
    ((t+1)*(min g b+1) < g) ↔ ((t+1)*(b+1) < g) := by
  by_cases h : b ≤ g
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega : g≤b)]
    have := (prodgt t g).2; have := (prodgt t b).2; omega
theorem capped_join (e s z : W) (i j g : Nat) (A : Lang) (d : Bool) (y : W) :
    joinRun (levels g) g d (cut g A) y e i z s j =
    if (sz y^i+1)*(min g (cost s j (sz y^i))+1)<g then
      run (sz y^i) d e (fun w => run (min g (cost s j (sz w))) false z A w) y else false := by
  unfold joinRun
  simp only [product_cut]
  split
  · rename_i h
    obtain ⟨f1,f2⟩ := prodgt (sz y^i) (cost s j (sz y^i))
    rw [lower (f1.trans h)]
    apply local_run
    intro w hw
    have a := Nat.lt_of_le_of_lt (cmono s j hw) (f2.trans h)
    rw [min_eq_right a.le]
    exact trim a _ _ _ _
  · rfl

theorem clocked_join (he : Clocked allow e) (hz : Clocked false z) (s : W) (i j : Nat) :
    Clocked allow (p (u 3) (p (p e (u i)) (p z (p s (u j))))) := by
  have q := (powerSize i).comp right
  have g := cappedCost q left s j
  have test := ((incr.comp q).mul (incr.comp g)).lt left
  have res := ambientInline he (q.pair right) (provider_ok hz s j)
  have w := if_uniform test res (run_decider (constDec false))
  unfold Clocked
  convert w using 1
  funext A d x
  let y := r x
  let n := num (l x)
  change joinRun (levels n) n (modeBit allow d) (cut n A) y e i z s j =
    if decide ((sz y^i+1)*(min n (cost s j (sz y^i))+1)<n) then
      run (sz y^i) (modeBit allow d) e (provider z s j A x) y else false
  simp only [decide_eq_true_eq]; exact capped_join e s z i j n A (modeBit allow d) y

theorem clocked_det (he : Clocked false e) (i : Nat) : Clocked true (p (u 2) (p e (u i))) := by
  have q := (powerSize i).comp right
  have w := uniformGuard (uniformDet he) (q.pair right) (q.lt left) queryQ
  unfold Clocked; convert w using 1
  funext A d x
  let y := r x
  let n := num (l x)
  change (if sz y^i < n then levels n (sz y^i) false e (cut n A) y else false) =
    if decide (sz y^i<n) then run (sz y^i) false e A y else false
  simp only [decide_eq_true_eq]; split
  · exact trim (by assumption) _ _ _ _
  · rfl
theorem clocked_empty (he : Clocked allow e) (i : Nat) : Clocked allow (p (u 10) (p e (u i))) := by
  have q := (powerSize i).comp right
  have w := uniformGuard he (q.pair right) (q.lt left) (constDec false)
  unfold Clocked; convert w using 1
  funext A d x
  let y := r x
  let n := num (l x)
  change (if sz y^i < n then levels n (sz y^i) (modeBit allow d) e nilO y else false) =
    if decide (sz y^i<n) then run (sz y^i) (modeBit allow d) e nilO y else false
  simp only [decide_eq_true_eq]; split
  · rw [lower (by assumption : sz y^i < n)]
  · rfl

theorem clocked_packet (hz : Clocked false z) (e : W) (i j : Nat) :
    Clocked true (p (u 5) (p (p e (u i)) (p z (u j)))) := by
  have q := (request_ok e i).comp right
  have m := (powerSize j).comp q
  have test := ((sizeFn.comp q).lt left).conj (m.lt left)
  have w := uniformGuard (uniformDet hz) (m.pair q) test queryQ
  unfold Clocked; convert w using 1
  funext A d x
  let y := pkt e (r x) (sz (r x)^i)
  let n := num (l x)
  change (if sz y<n ∧ sz y^j<n then levels n (sz y^j) false z (cut n A) y else false) =
    if (decide (sz y<n) && decide (sz y^j<n)) then run (sz y^j) false z A y else false
  simp only [Bool.and_eq_true,decide_eq_true_eq]; split
  · rename_i h; exact trim h.2 _ _ _ _
  · rfl
#print axioms clocked_join
#print axioms clocked_exceptions


theorem clocked_outer_aux {a x : Fn} (he : Clocked false e) (ha : Realizes a)
    (hx : Realizes x) (j : Nat) :
    TapeUniform (fun A _ w => outer (levels (num (l w))) (num (l w))
      (cut (num (l w)) A) e j (num (a A w)) (x A w)) := by
  let v := wrap e j
  have c := child_ok v ha hx
  have m := (powerSize j).comp c
  have check1 := (m.lt left).conj ((sizeFn.comp c).lt left)
  have check2 := (ha.lessEq (sizeFn.comp hx)).conj ((constant (u (sz v))).lessEq ha)
  have w := uniformGuard (uniformDet he) (m.pair c) (check1.conj check2) queryQ
  convert w using 1
  funext A _ z
  let n := num (a A z)
  let y := x A z
  let g := num (l z)
  let q := child v n y
  change (if sz q^j<g ∧ sz q<g then
    if n ≤ sz y ∧ sz v ≤ n then levels g (sz q^j) false e (cut g A) q else false
    else false) =
    if ((decide (sz q^j<g) && decide (sz q<g)) && (decide (n≤sz y) && decide (sz v≤n))) then
      run (sz q^j) false e A q else false
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i h; simp only [h,true_and]
    split
    · exact trim h.1 _ _ _ _
    · rfl
  · rename_i h; simp only [h,false_and,if_false]
theorem clocked_outer (he : Clocked false e) (j a : Nat) :
    Clocked true (p (u 8) (p (p e (u j)) (u a))) :=
  clocked_outer_aux he (constant (u a)) right j
theorem clocked_index (he : Clocked false e) (j a : Nat) :
    Clocked true (p (u 8) (p (p e (u j)) (p (u 0) (u a)))) := by
  have w := clocked_outer_aux he (left.comp right) (right.comp right) j
  have h := if_uniform ((constant (u a)).lessEq (left.comp right)) w (run_decider (constDec false))
  unfold Clocked; convert h using 1
  funext A d x
  let g := num (l x)
  let y := r x
  change (if a ≤ num (l y) then outer (levels g) g
    (cut g A) e j (num (l y)) (r y) else false) =
      (if decide (a ≤ num (l y)) then outer (levels g) g
    (cut g A) e j (num (l y)) (r y) else false)
  simp only [decide_eq_true_eq]
end Cofinal.Tape.TM
