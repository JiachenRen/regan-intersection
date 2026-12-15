import TapeDecode

/-! Test a witness before invoking its potentially expensive report.
All clocks, including the double exponential toll, saturate at n+1. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d i x j g n b h : Fn}

theorem add_cap (g a b : Nat) : min g (min g a+min g b) = min g (a+b) := by omega
theorem Realizes.capAdd {f a b : Lang → W → Nat}
    (hg : Realizes (fun A w => u (f A w)))
    (ha : Realizes (fun A w => u (min (f A w) (a A w))))
    (hb : Realizes (fun A w => u (min (f A w) (b A w)))) :
    Realizes (fun A w => u (min (f A w) (a A w + b A w))) := by
  have t := hg.minVal (ha.add hb)
  convert t using 1
  funext A w
  exact congrArg u (add_cap _ _ _).symm

theorem Realizes.entryFn (hd : Realizes d) (hi : Realizes i) :
    Realizes (fun A w => entry (d A w) (num (i A w))) := by
  have a := word_ok.comp hi
  have c := (constant poly).pair ((constant (u 0)).pair (left.comp a))
  have e := Realizes.cond (zeroQ.on (left.comp hd)) (c.pair (right.comp a)) ((right.comp hd).pair a)
  convert e using 1
  funext A w
  simp only [entry,decide_eq_true_eq]

theorem mode_test (hd : Realizes d) : Decides (fun A w => decide (mode (d A w))) := by
  have e := (fixedEq (u 1)).on (left.comp hd)
  convert e using 1

theorem cap_task (hg : Realizes g) (hd : Realizes d) (hi : Realizes i)
    (hx : Realizes x) (hj : Realizes j) :
    Realizes (fun A w => u (min (num (g A w))
      (task (d A w) (num (i A w)) (x A w) (num (j A w))))) := by
  have z := hd.entryFn hi
  have m := hg.capCost (sizeFn.comp hx) (left.comp (left.comp z)) (left.comp (right.comp z))
  have h := Realizes.cond (mode_test hd) (hg.minVal hj) m
  convert h using 1
  funext A w; simp only [task,decide_eq_true_eq]; split <;> rfl

theorem cap_rank (hg : Realizes g) (hd : Realizes d) (hi : Realizes i)
    (hx : Realizes x) :
    Realizes (fun A w => u (min (num (g A w))
      (rank (d A w) (num (i A w)) (x A w)))) := by
  have o := right.comp (left.comp (hd.entryFn hi))
  have t := cap_task hg hd hi hx (constant (u 0))
  have h := Realizes.cond (numZero.on (left.comp o)) (hg.minVal (right.comp o)) t
  convert h using 1
  funext A w; simp only [rank,decide_eq_true_eq]; split <;> rfl

theorem cap_mass (hg : Realizes g) (hd : Realizes d) (hi : Realizes i)
    (hx : Realizes x) (hj : Realizes j) :
    Realizes (fun A w => u (min (num (g A w))
      (mass (d A w) (num (i A w)) (x A w) (num (j A w))))) := by
  have a := (((sizeFn.comp hd).add hi).add (sizeFn.comp (hd.entryFn hi))).add (sizeFn.comp hx)
  have m := hg.minVal (a.add hj)
  have t := cap_task hg hd hi hx hj
  have r := cap_rank hg hd hi hx
  let G := fun A w => num (g A w)
  have v : Realizes (fun A w => u (G A w)) := numbered.comp hg
  unfold mass
  exact v.capAdd (v.capAdd m t) r

theorem cap_toll_eq (m g : Nat) :
    min g (min g m + min g (2^min g (2^(min g m+2)))) = min g (toll m) := by
  rw [cap_exp_two,add_cap]
  unfold toll
  by_cases h : m ≤ g
  · rw [min_eq_right h]
  · have a : g ≤ 2^((min g m)+2) := by
      have := low (min g m+2); omega
    have b : g ≤ 2^(m+2) := by have := low (m+2); omega
    have := low (2^(min g m+2)); have := low (2^(m+2))
    omega

theorem cap_toll {f m : Lang → W → Nat} (hg : Realizes (fun A w => u (f A w)))
    (hm : Realizes (fun A w => u (min (f A w) (m A w)))) :
    Realizes (fun A w => u (min (f A w) (toll (m A w)))) := by
  have c := constant (u 2)
  have h := hg.minVal (hm.add (c.capPow hg (c.capPow hg (hm.add c))))
  convert h using 1
  funext A w; exact congrArg u (cap_toll_eq ..).symm

def eligible (d : W) (i b n h j : Nat) : Bool :=
  let x := word h
  (decide (b ≤ sz x) && decide (sz x ≤ n)) && decide (toll (mass d i x j) ≤ n)

theorem eligibility (hd : Realizes d) (hi : Realizes i) (hb : Realizes b)
    (hn : Realizes n) (hh : Realizes h) (hj : Realizes j) :
    Decides (fun A w => eligible (d A w) (num (i A w)) (num (b A w)) (num (n A w))
      (num (h A w)) (num (j A w))) := by
  have x := word_ok.comp hh
  have s := sizeFn.comp x
  have g := incr.comp hn
  have p := cap_toll (f:=fun A w => num (n A w)+1) g (cap_mass g hd hi x hj)
  have y := ((hb.lessEq s).conj (s.lessEq hn)).conj (p.lessEq hn)
  convert y using 1
  funext A w
  apply Bool.eq_iff_iff.mpr
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right (fun _ => show _ ↔ min (num (n A w)+1) _ ≤ num (n A w) by omega)

theorem eligible_pay {d : W} {i b n h j : Nat} (ok : eligible d i b n h j = true) :
    let m := mass d i (word h) j
    m < n ∧ (m+1)^2 ≤ n ∧ visits m ≤ n^2 := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
  have t := ok.2
  refine ⟨?_,(tollSquare _).trans t,(visit_bound _).trans (Nat.pow_le_pow_left t _)⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide : 0<2))) t

#print axioms eligibility
#print axioms eligible_pay
end Cofinal.Tape.TM
