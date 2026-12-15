import TapeCapacity

/-! Full polynomial equivalence. The machine executing a packet is fixed
before its oracle, mode, program, input or unary deadline is supplied. -/
namespace Cofinal.Tape
open W TM
set_option autoImplicit false
set_option maxHeartbeats 1800000

def packetRun (A : Lang) (d : Bool) (w : W) :=
  run (time w) d (l (l w)) A (r (l w))

theorem packet_uniform : TapeUniform packetRun := by
  obtain ⟨e,k,he⟩ := StackVM.access
  obtain ⟨n,M,j,h⟩ := ambientPacket (request_ok e k) (StackVM.equipped_ok e k)
  exact ⟨n,M,j,fun A d x =>
    (h A d x).trans (congrArg some (StackVM.equipped_spec he A d x))⟩

theorem eight_tapes {F : Lang → Bool → Lang} (h : TapeUniform F) :
    ∃ (M : Machine 8) (k : Nat), ∀ A d w,
      eval M A d (sz w^k) (start 8 w) = some (F A d w) := by
  obtain ⟨e,k,t⟩ := (uniform_equivalence F).mpr h
  exact ⟨TM.machine e k,TM.degree e k,fun A d x =>
    (to_tape e k A d x).trans (congrArg some (t A d x))⟩

theorem universal_run :
    ∃ (M : Machine 8) (k : Nat), ∀ A d e x g,
      eval M A d (sz (pkt e x g)^k) (start 8 (pkt e x g)) = some (run g d e A x) := by
  obtain ⟨M,k,h⟩ := eight_tapes packet_uniform
  exact ⟨M,k,fun A d e x g => h A d (pkt e x g)⟩

theorem all_clocked (e : W) : Clocked true e := by
  have init := ((constant e).pair right).pair (numbered.comp left)
  exact uniformGuard packet_uniform init (constDec true) queryQ

theorem run_to_tape (e : W) (k : Nat) :
    ∃ (M : Machine 8) (j : Nat), ∀ A d x,
      eval M A d (sz x^j) (start 8 x) = some (run (sz x^k) d e A x) :=
  eight_tapes ((all_clocked e).supports k)

theorem time_eq_standard (A : Lang) (d : Bool) : Time poly A d = Standard A d := by
  funext L
  apply propext
  refine ⟨?_,standard_in_time A d L⟩
  intro h
  obtain ⟨e,k,he⟩ := (ptime A d L).mp h
  obtain ⟨M,j,v⟩ := run_to_tape e k
  exact ⟨8,M,j,fun x => (v A d x).trans (congrArg some (he x))⟩

theorem classes : ∀ A, P A = StandardP A ∧ NP A = StandardNP A :=
  fun A => ⟨time_eq_standard A false,time_eq_standard A true⟩

theorem full_uniform (F : Lang → Bool → Lang) :
    (∃ e k, ∀ A d x, run (sz x^k) d e A x = F A d x) ↔ TapeUniform F := by
  constructor
  · rintro ⟨e,k,h⟩
    obtain ⟨M,j,v⟩ := run_to_tape e k
    exact ⟨8,M,j,fun A d x => (v A d x).trans (congrArg some (h A d x))⟩
  · rintro ⟨n,M,k,h⟩
    exact ⟨image M,expand n k,fun A d x => compile_uniform M k A d x _ (h A d x)⟩

theorem polynomial_equivalence :
    (∀ (n : Nat) (M : Machine n) (k : Nat), ∀ A d x v,
      eval M A d (sz x^k) (start n x) = some v →
      run (sz x^expand n k) d (image M) A x = v) ∧
    (∀ e k, ∃ (M : Machine 8) (j : Nat), ∀ A d x,
      eval M A d (sz x^j) (start 8 x) = some (run (sz x^k) d e A x)) ∧
    (∀ A, P A = StandardP A ∧ NP A = StandardNP A) ∧
    (∀ F, (∃ e k, ∀ A d x, run (sz x^k) d e A x = F A d x) ↔ TapeUniform F) :=
  ⟨fun _ M k => compile_uniform M k,run_to_tape,classes,full_uniform⟩

#print axioms packet_uniform
#print axioms universal_run
#print axioms run_to_tape
#print axioms time_eq_standard
#print axioms classes
#print axioms full_uniform
#print axioms polynomial_equivalence
end Cofinal.Tape
