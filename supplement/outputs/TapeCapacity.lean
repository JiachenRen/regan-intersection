import TapeReports

/-! Absorption of the deterministic replay into a polynomial. The
exponent depends on the fixed interpreter, never on the loaded code. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 1600000

def coefficient (k : Nat) := (10*(k+1))^k
def capacity (k g : Nat) := (g+2)^(coefficient k+21)

theorem absorb_power (m k : Nat) : (10*(m+1))^k ≤ coefficient k * 2^m := by
  let q := m/(k+1)
  have h : q*(k+1) ≤ m ∧ m < q*(k+1)+(k+1) := by
    have a := Nat.mod_add_div m (k+1)
    rw [Nat.mul_comm] at a
    have b := Nat.mod_lt m (Nat.succ_pos k)
    change m%(k+1) < k+1 at b
    dsimp only [q];omega
  have j : m+1 ≤ (k+1)*2^q := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left (k+1) (low q))
    rw [Nat.mul_succ,Nat.mul_comm (k+1)]
    omega
  have t := Nat.pow_le_pow_left (Nat.mul_le_mul_left 10 j) k
  rw [← Nat.mul_assoc,Nat.mul_pow _ (2^q),← Nat.pow_mul] at t
  exact t.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left q (Nat.le_succ k)).trans h.1)))

theorem capacity_ge (k g : Nat) : g ≤ capacity k g :=
  Nat.le_trans (by omega : g ≤ g+2) (Nat.le_self_pow (by omega : coefficient k+21 ≠ 0) _)
theorem capacity_pays (k g m : Nat) (h : toll m ≤ g) : Pays (capacity k g) k m := by
  have base : 2^(2^m) ≤ g+2 := by
    have u := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m ≤ m+2)
    have v := Nat.pow_le_pow_right (by decide : 0<2) u
    unfold toll at h;omega
  have big := Nat.pow_le_pow_left base (coefficient k+21)
  rw [← Nat.pow_mul] at big
  have aux := low m
  have q : 2^m * (coefficient k+21) = coefficient k * 2^m + 21*2^m := by
    rw [Nat.mul_comm,Nat.add_mul]
  intro x b
  constructor
  · rw [show (4:Nat)=2^2 by decide,← Nat.pow_mul]
    apply Nat.le_trans _ big
    apply Nat.pow_le_pow_right (by decide)
    omega
  · have f := (Nat.pow_le_pow_left b k).trans (absorb_power m k)
    apply Nat.le_trans _ big
    apply Nat.pow_le_pow_right (by decide)
    omega

def reportBook (e : W) (k g : Nat) := reportTable e k (capacity k g) g
theorem reportBook_ok (e : W) (k : Nat) {G : Fn} (hg : Realizes G) :
    Realizes (fun B x => reportBook e k (num (G B x))) := by
  have h := reportTable_ok e k ((hg.add (constant (u 2))).pow (coefficient k+21)) hg
  refine same_fn h ?_
  intro B x
  simp only [reportBook,capacity,show ∀ n, num (u n)=n from fun _ => rfl]
theorem reportBook_spec {e : W} {k : Nat} (he : Access e k) (g : Nat) :
    Reports (reportBook e k g) g :=
  reportTable_eq (g:=g) (L:=capacity k g) he (capacity_ge k g) (capacity_pays k g)

theorem same_dec {f g : Condition} (hf : Decides f) (h : ∀ A w, f A w = g A w) : Decides g := by
  have he : f = g := funext fun A => funext (h A)
  rw [← he]; exact hf

def equipped (e : W) (k : Nat) : Family := fun A x =>
  separated A (readTable (reportBook e k (time x)))
theorem equipped_ok (e : W) (k : Nat) : Parametric (equipped e k) := by
  have ht := reportBook_ok e k (right.comp left)
  have v := right.comp right
  have p := zeroQ.on (left.comp right)
  have d := dec_ite p (queryQ.on v) (readTable_ok ht v)
  unfold Parametric
  refine same_dec d ?_
  intro A y
  simp only [equipped,separated,time,decide_eq_true_eq]

theorem equipped_spec {e : W} {k : Nat} (he : Access e k) (A : Lang) (d : Bool) (x : W) :
    table (sz x^k) d e (equipped e k A x) x =
      run (time x) d (l (l x)) A (r (l x)) := by
  have a : Enough (equipped e k A x) (time x) := reportBook_spec he (time x)
  rw [he _ _ _ a]
  rfl

#print axioms reportBook_spec
#print axioms equipped_spec
end Cofinal.Tape.TM.StackVM
