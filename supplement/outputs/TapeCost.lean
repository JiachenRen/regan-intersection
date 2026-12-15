import TapeClosures

/-! Saturation at the caller's budget. No generation of overlong unary
powers, including on a failed clock guard. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem mul_cap (a b g : Nat) : min g (min g a*b) = min g (a*b) := by
  by_cases h : a ≤ g
  · rw [min_eq_right h]
  · cases b with
    | zero => simp
    | succ b =>
      rw [min_eq_left (by omega : g ≤ a),min_eq_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos b)),
        min_eq_left ((by omega : g ≤ a).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos b)))]
theorem pow_cap (a b g : Nat) : min g ((min g a)^b) = min g (a^b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm _ (min g a),mul_cap,Nat.mul_comm a,
      ← mul_cap _ a g,ih,mul_cap]
theorem Realizes.minVal {f g : Fn} (a : Realizes f) (b : Realizes g) :
    Realizes (fun A x => u (min (num (f A x)) (num (g A x)))) := by
  have w := Realizes.cond (a.lessEq b) (numbered.comp a) (numbered.comp b)
  convert w using 1
  funext A x; simp only [decide_eq_true_eq]
  split <;> rename_i e
  · rw [min_eq_left e]
  · rw [min_eq_right (by omega)]

def fixedData (x : W) := p (u (num (l x))) (u (num (l (r x))))
def base (x : W) := num (l x)
def limit (x : W) := num (l (r x))
def exponent (x : W) := num (r (r x))
def powState (x : W) (i : Nat) :=
  p (fixedData x) (u (min (limit x) (base x^i)))
theorem capped_power :
    Realizes (fun _ x => u (min (limit x) (base x^exponent x))) := by
  have n := numbered.comp (right.comp right)
  have a := numbered.comp left
  have b := numbered.comp (left.comp right)
  have ini := n.pair ((a.pair b).pair (b.minVal (constant (u 1))))
  have step := left.pair ((right.comp left).minVal (right.mul (left.comp left)))
  have result := repeat_ok (N:=fun _ x => exponent x) (s:=fun _ x => powState x)
    ini step 14
    (by intro _ x; simp only [powState,Nat.pow_zero]; rfl)
    (by
      intro _ x i _
      change p (fixedData x) (u (min (limit x) (min (limit x) (base x^i)*base x))) = _
      rw [mul_cap,← Nat.pow_succ]; rfl)
    (by
      intro _ x i _
      have h1 := small x; have h2 := small (l x); have h3 := small (r x)
      have h4 := small (l (r x)); have h5 := small (r (r x))
      change exponent x-i+2+(base x+2+(limit x+2)+(min (limit x) (base x^i)+2)) ≤ sz x^14
      apply linear_pow (two x) 4 8
      have h := Nat.min_le_left (limit x) (base x^i)
      dsimp only [exponent,limit,base] at h ⊢
      omega)
  exact right.comp result

theorem Realizes.capPow {f g e : Fn} (a : Realizes f) (b : Realizes g) (c : Realizes e) :
    Realizes (fun A x => u (min (num (g A x)) (num (f A x)^num (e A x)))) := by
  have t := capped_power.comp (a.pair (b.pair c))
  exact t

-- Increase a counter until reaching a representable threshold.
theorem threshold {P : Condition} (h : Decides P) (k : Nat → Nat)
    (bk : ∀ n, k n ≤ n)
    (hit : ∀ A n m, P A (p (u n) (u m)) = true ↔ m < k n) :
    Realizes (fun _ x => u (k (num x))) := by
  have ini := numbered.pair (numbered.pair (constant (u 0)))
  have inc := left.pair (Realizes.cond h (incr.comp right) right)
  let s := fun (_ : Lang) x i => p (u (num x)) (u (min i (k (num x))))
  have it := repeat_ok (N:=fun _ x => num x) (s:=s) ini inc 11
    (by intros; simp [s,countState])
    (by
      intro A x i _
      change p (u (num x)) (if P A (p (u (num x)) (u (min i (k (num x))))) then
        u (min i (k (num x))+1) else u (min i (k (num x)))) = p (u (num x)) (u (min (i+1) (k (num x))))
      simp only [hit]; split <;> congr 2 <;> omega)
    (by
      intro _ x i _
      have h1 := small x; have h2 := bk (num x)
      change num x-i+2+(num x+2+(min i (k (num x))+2)) ≤ sz x^11
      apply linear_pow (two x) 3 6
      omega)
  have w := right.comp it
  convert w using 1
  funext A x; simp only [s,r,min_eq_right (bk (num x))]

theorem root_le_self (q n : Nat) : root q n ≤ n := by
  unfold root; exact Nat.find_min' _ (Nat.le_self_pow (by omega) _)
theorem root_test (q m n : Nat) : m^(q+1) < n ↔ m < root q n := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro e
    exact Nat.not_le_of_lt h ((root_ge q n).trans (Nat.pow_le_pow_left e _))
  · intro h
    apply Nat.lt_of_not_ge
    intro e
    exact Nat.not_le_of_lt h (by unfold root; exact Nat.find_min' _ e)
theorem rootFn (q : Nat) : Realizes (fun _ x => u (root q (num x))) := by
  have h := (right.pow (q+1)).lt left
  exact threshold h (root q) (root_le_self q) (fun _ n m => by
    change decide (m^(q+1) < n) = true ↔ m < root q n
    rw [decide_eq_true_eq,root_test])
theorem logarithm : Realizes (fun _ x => u (Nat.log 2 (num x))) := by
  have t := (constant (u 2)).capPow (incr.comp left) (incr.comp right)
  have h := t.lessEq left
  apply threshold h (Nat.log 2)
  · intro n
    cases n with
    | zero => simp
    | succ n => exact (low _).le.trans (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
  · intro _ n m
    change decide (min (n+1) (2^(m+1)) ≤ n) = true ↔ m < Nat.log 2 n
    rw [decide_eq_true_eq]
    have h1 : min (n+1) (2^(m+1)) ≤ n ↔ 2^(m+1) ≤ n := by omega
    rw [h1]
    cases n with
    | zero => simp
    | succ n => exact Nat.pow_le_iff_le_log (by decide : 1<2) (Nat.succ_ne_zero _)


theorem factorFn (s : W) :
    Realizes (fun _ x => u (min (num (r x)) (factor s (num (l x))))) := by
  match s with
  | p (u a) (u b) =>
    have e := (incr.comp (logarithm.comp left)).pow a
    have h := (constant (u 2)).capPow right ((rootFn b).comp e)
    exact h
  | u _ | p (p _ _) _ | p (u _) (p _ _) =>
    exact right.minVal (constant (u 1))

theorem factor_mul (n f j g : Nat) : min g (n * (min g f)^j) = min g (n * f^j) := by
  rw [Nat.mul_comm n,← mul_cap _ n g,pow_cap,mul_cap,Nat.mul_comm]
theorem costFn (s : W) (j : Nat) :
    Realizes (fun _ x => u (min (num (r x)) (cost s j (num (l x))))) := by
  have a := left.pow j
  have f := (factorFn s).comp (a.pair right)
  have h := right.minVal (a.mul (f.pow j))
  convert h using 1
  funext _ x
  change u (min (num (r x)) (cost s j (num (l x)))) =
    u (min (num (r x)) (num (l x)^j*(min (num (r x)) (factor s (num (l x)^j)))^j))
  rw [factor_mul]; rfl
theorem cappedCost {a b : Fn} (h : Realizes a) (g : Realizes b) (s : W) (j : Nat) :
    Realizes (fun A x => u (min (num (b A x)) (cost s j (num (a A x))))) :=
  (costFn s j).comp (h.pair g)
theorem costGuard {a b : Fn} (h : Realizes a) (g : Realizes b) (s : W) (j : Nat) :
    Decides (fun A x => decide (cost s j (num (a A x)) < num (b A x))) := by
  have c := (cappedCost h g s j).lt g
  convert c using 1
  funext A x
  change decide (cost s j (num (a A x)) < num (b A x)) =
    decide (min (num (b A x)) (cost s j (num (a A x))) < num (b A x))
  apply Bool.eq_iff_iff.mpr
  simp
#print axioms costFn
end Cofinal.Tape.TM
