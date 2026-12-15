import TapeCost

/-! An exact saturation identity and a regression test for the order of
integer roots and clipping. Both clocks in the example fit the caller. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false

theorem cap_root (q m r : Nat) :
    root q (min (r^(q+1)) m) = min r (root q m) := by
  have e (i : Nat) : i < root q (min (r^(q+1)) m) ↔ i < min r (root q m) := by
    rw [← root_test,lt_min_iff,lt_min_iff,← root_test]
    have p : i^(q+1)<r^(q+1) ↔ i<r := by
      constructor
      · intro h
        apply Nat.lt_of_not_ge
        exact fun e => Nat.not_le_of_lt h (Nat.pow_le_pow_left e _)
      · intro h
        exact Nat.pow_lt_pow_left h (Nat.succ_ne_zero _)
    rw [p]
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun h => (Nat.lt_irrefl _) ((e _).mp h))
  · exact Nat.le_of_not_gt (fun h => (Nat.lt_irrefl _) ((e _).mpr h))

theorem cap_root_factor (q m g : Nat) :
    min g (2^root q (min ((Nat.log 2 g+1)^(q+1)) m)) = min g (2^root q m) := by
  rw [cap_root]
  rcases Nat.le_total (root q m) (Nat.log 2 g+1) with h | h
  · rw [min_eq_right h]
  · have hg := (Nat.lt_pow_succ_log_self (by decide : 1<2) g).le
    rw [min_eq_left h,min_eq_left hg,min_eq_left (hg.trans (Nat.pow_le_pow_right (by decide) h))]

theorem root_exact (q n k : Nat) (l : k^(q+1)<n) (r : n ≤ (k+1)^(q+1)) :
    root q n=k+1 := by
  have f := (root_test q k n).mp l
  have w : ¬k+1 < root q n := fun h => Nat.not_lt_of_le r ((root_test ..).mpr h)
  omega
def testScale := p (u 8) (u 7)
def testInner := p (u 6) (u 4)
def testOuter := p (u 9) (p (p testInner (p testScale (u 1))) (p (u 0) (u 0)))
def earlyClip := 4*2^root 7 (min 64 (3^8))
theorem simple6 (a g : Nat) (A : Lang) (x : W) :
    run g false (p (u 6) (u a)) A x = cut g A (pad a x) := rfl
theorem simple9 (s e x : W) (g : Nat) (A : Lang) (b : cost s 1 (sz x)<g) :
    run g false (p (u 9) (p (p e (p s (u 1))) (p (u 0) (u 0)))) A x =
      run (cost s 1 (sz x)) false e A x := by
  conv => lhs; unfold run; simp only [body,Nat.not_lt_zero,if_false,if_pos b]
  exact trim b _ _ _ _
theorem clipping_regression :
    cost testScale 1 4 = 32 ∧ earlyClip = 16 ∧
    run 64 false testOuter (fun _ => true) (u 2) = true ∧
    run earlyClip false testInner (fun _ => true) (u 2) = false := by
  have he : Nat.log 2 4=2 := Nat.log_pow (by decide : 1<2) 2
  have h1 : root 7 (3^8) = 3 := root_exact 7 (3^8) 2 (by decide) (by decide)
  have h2 : root 7 (min 64 (3^8)) = 2 := root_exact 7 (min 64 (3^8)) 1 (by decide) (by decide)
  have c : cost testScale 1 4 = 32 := by
    change 4^1*(2^root 7 ((Nat.log 2 (4^1)+1)^8))^1 = 32
    simp only [Nat.pow_one,he,show 2+1=3 from rfl,h1]
  have e : earlyClip = 16 := by rw [earlyClip,h2]
  refine ⟨c,e,?_,?_⟩
  · have h : cost testScale 1 (sz (u 2)) < 64 := c.trans_lt (by decide : 32 < 64)
    unfold testOuter
    have q := simple9 testScale testInner (u 2) 64 (fun _ => true) h
    change run 64 false testOuter _ (u 2) = run (cost testScale 1 4) false testInner _ (u 2) at q
    refine q.trans ?_
    rw [c]; unfold testInner; rw [simple6]
    exact if_pos (by decide : 22≤32)
  · rw [e]; unfold testInner; rw [simple6]
    exact if_neg (by decide : ¬22≤16)
#print axioms clipping_regression
end Cofinal.Tape.TM
