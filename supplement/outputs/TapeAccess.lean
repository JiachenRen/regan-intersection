import TapeCases

/-! Compile the stack machine once. Its second port is only constrained
on reports whose toll is affordable at the packet's *deadline*. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 300

def beginState : Fn := fun _ w => enter true (u 0) (time w) (l (l w)) (r (l w)) (u 0)
def mainBit (B : Lang) (d : Bool) (w : W) :=
  run (time w) d (l (l w)) (fun y => B (p (u 0) y)) (r (l w))
theorem begin_ok : Realizes beginState := enter_ok (constDec true) (constant (u 0)) right
  (left.comp left) (right.comp left) (constant (u 0))
def budget (n : Nat) := charge n (5*(n+1))
theorem driver_space (n : Nat) (h : 2 ≤ n) : 2+budget n * allowance n ≤ n^275 := by
  have a : n+1 ≤ n^4 := linear_pow h 1 1 (by omega)
  have b : 5*(n+1)+4 ≤ n^16 := linear_pow h 5 9 (by omega)
  have c : budget n ≤ n^20 := prod_pow a b
  have d : envUnit n ≤ n^50 := linear_pow h 8 40 (by unfold envUnit;omega)
  have f : dataLimit n ≤ n^84 := iter_pow (linear_pow h 3 2 (Nat.le_refl _))
  have g : (n+1)*envUnit n + dataLimit n ≤ n^139 := sum_pow h (prod_pow a d) f
  have z : 10*n+100 ≤ n^112 := linear_pow h 10 100 (by omega)
  have a1 : allowance n ≤ n^252 := by
    unfold allowance; rw [Nat.add_assoc _ (10*n)]; exact sum_pow h g z
  exact sum_pow h (const_pow h 2) (prod_pow c a1)

theorem driver_path (B : Lang) (d : Bool) (x : W) (h : Enough B (time x)) :
    Path advance B d (sz x^275) (sz x^275) (beginState B x) (mainBit B d x) := by
  let w : World := ⟨advance,B,d,sz x^275,sz x⟩
  have a := small x; have b := small (l x); have := small (r x)
  have hg : time x ≤ w.N := by change num (r x) ≤ sz x; omega
  have host : Host w (time x) (5*(sz x+1)) (u 0) (fun y => B (p (u 0) y)) :=
    bare_host (advance_serves rfl) hg false
  let T := charge (time x) (5*(sz x+1))
  have ub := driver_space (sz x) (two x)
  have room : Room w (u 0) T := by
    have e : T ≤ budget (sz x) := charge_mono hg (Nat.le_refl _)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ e) 2).trans ub
  have v := full_driver w rfl (time x) hg h true _ _ _ (l (l x)) (r (l x)) (u 0)
    host (b.1.trans a.1) (b.2.1.trans a.1) room
  have s := v id 0 (fun _ _ => rfl) (fun b _ => by cases b <;> exact .done _ _)
  change Path advance B d (sz x^275) (T+0) (beginState B x)
    (run (time x) (d && true) (l (l x)) (fun y => B (p (u 0) y)) (r (l x))) at s
  rw [Bool.and_true,Nat.add_zero] at s
  have cap : 0 < allowance w.N := by unfold allowance;omega
  have e := Nat.le_mul_of_pos_right T cap
  exact s.increase (Nat.le_refl _) (e.trans ((Nat.le_add_left ..).trans room))

def Access (e : W) (k : Nat) :=
  ∀ B d x, Enough B (time x) → table (sz x^k) d e B x = mainBit B d x
theorem access : ∃ e k, Access e k := by
  obtain ⟨M,k,ok⟩ := controller_on (Q:=fun B x => Enough B (time x)) (L:=mainBit)
    begin_ok advance_ok 275 driver_path
  exact ⟨image M,expand 8 k,fun B d x h => from_tape M k B d x _ (ok B d x h)⟩

#print axioms access
end Cofinal.Tape.TM.StackVM
