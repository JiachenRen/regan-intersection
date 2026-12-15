import TapeBinary

/-! Exact clocks with all operands, including both scale parameters,
read from the input. Arithmetic is independent of the oracle. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem searchCap {P : Condition} (h : Decides P) (k : W → Nat)
    (hit : ∀ A x i, P A (p x (u i)) = true ↔ i < k x) :
    Realizes (fun _ x => u (min (num (l x)) (k x))) := by
  have ini := (numbered.comp left).pair (ident.pair (constant (u 0)))
  have inc := left.pair (Realizes.cond h (incr.comp right) right)
  let s := fun (_ : Lang) x i => p x (u (min i (k x)))
  have it := repeat_ok (N:=fun _ x => num (l x)) (s:=s) ini inc 11
    (by intros; simp [s,countState])
    (by
      intro A x i _
      change p x (if P A (p x (u (min i (k x)))) then
        u (min i (k x)+1) else u (min i (k x))) = p x (u (min (i+1) (k x)))
      simp only [hit]; split <;> congr 2 <;> omega)
    (by
      intro _ x i hi
      have h1 := small x; have h2 := small (l x)
      change i ≤ num (l x) at hi
      change num (l x)-i+2+(sz x+(min i (k x)+2)) ≤ sz x^11
      apply linear_pow (two x) 3 6
      omega)
  exact right.comp it

def rawRoot (x : W) := root (num (r (r (r x)))) (num (l (r x))^num (l (r (r x))))
theorem rawRoot_ok : Realizes (fun _ x => u (min (num (l x)) (rawRoot x))) := by
  have y := right.comp left
  have z := right.comp y
  have test := pow_compare _ _ _ _ right (incr.comp (right.comp z)) (left.comp y) (left.comp z)
  apply searchCap test rawRoot
  intro _ x i
  change decide (i^(num (r (r (r x)))+1)<num (l (r x))^num (l (r (r x)))) = true ↔ _
  rw [decide_eq_true_eq,root_test]; rfl

theorem Realizes.capRoot {g n a b : Fn} (hg : Realizes g) (hn : Realizes n)
    (ha : Realizes a) (hb : Realizes b) :
    Realizes (fun A x => u (min (num (g A x))
      (root (num (b A x)) (num (n A x)^num (a A x))))) :=
  rawRoot_ok.comp (hg.pair (hn.pair (ha.pair hb)))

theorem cap_exp_two (g t : Nat) : min g (2^min g t) = min g (2^t) := by
  rcases Nat.le_total t g with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h,min_eq_left (low _).le,min_eq_left (h.trans (low _).le)]

def rightScale (s : W) : Bool :=
  (paired nilO s && !(paired nilO (l s))) && !(paired nilO (r s))
theorem rightScale_ok : Decides (fun _ x => rightScale x) :=
  (paired_ok.conj (paired_ok.on left).neg).conj (paired_ok.on right).neg
theorem factor_data (g n : Nat) (s : W) :
    min g (factor s n) = if rightScale s then
      min g (2^min g (root (num (r s)) ((Nat.log 2 n+1)^num (l s)))) else min g 1 := by
  match s with
  | p (u a) (u b) =>
    simp [rightScale,paired,factor,l,r,num,cap_exp_two]
  | u _ | p (p _ _) _ | p (u _) (p _ _) => simp [rightScale,paired,l,r,factor]

theorem Realizes.capFactor {g n s : Fn} (hg : Realizes g) (hn : Realizes n)
    (hs : Realizes s) :
    Realizes (fun A x => u (min (num (g A x)) (factor (s A x) (num (n A x))))) := by
  have rt := hg.capRoot (incr.comp (logarithm.comp hn)) (left.comp hs) (right.comp hs)
  have t := Realizes.cond (rightScale_ok.on hs) ((constant (u 2)).capPow hg rt)
    (hg.minVal (constant (u 1)))
  convert t using 1
  funext A x
  rw [factor_data]; split <;> rfl

theorem saturate_cost (g n j : Nat) (s : W) :
    min g (min g (n^j)*min g ((min g (factor s (min g (n^j))))^j)) =
    min g (cost s j n) := by
  unfold cost
  rw [Nat.mul_comm,mul_cap,Nat.mul_comm,factor_mul]
  rcases Nat.le_total (n^j) g with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    have e (n m : Nat) (h : g ≤ n) : min g (n*factor s m^j) = g :=
      min_eq_left (h.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (factor_pos s m))))
    rw [e _ _ (Nat.le_refl _),e _ _ h]

theorem Realizes.capCost {g n s j : Fn} (hg : Realizes g) (hn : Realizes n)
    (hs : Realizes s) (hj : Realizes j) :
    Realizes (fun A x => u (min (num (g A x)) (cost (s A x) (num (j A x)) (num (n A x))))) := by
  have a := hn.capPow hg hj
  have f := hg.capFactor a hs
  have t := hg.minVal (a.mul (f.capPow hg hj))
  convert t using 1
  funext A x
  rw [← saturate_cost]; rfl

def readCost (x : W) :=
  min (num (l x)) (cost (l (r x)) (num (l (r (r x)))) (num (r (r (r x)))))
theorem runtime_cost : Realizes (fun _ x => u (readCost x)) :=
  left.capCost (right.comp (right.comp right)) (left.comp right) (left.comp (right.comp right))

#print axioms runtime_cost
end Cofinal.Tape.TM
