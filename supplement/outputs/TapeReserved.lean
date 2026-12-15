import TapeScaled

/-! Operational simulation for fixed reserved forms. A program is
supported at all power clocks. Translation is uniform over the oracle
and the mode. Every constructor below has an actual tape implementation. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false
set_option maxHeartbeats 1800000

-- Includes malformed encodings of reserved instructions. This is a
-- first-order test on the program syntax, independent of execution.
def fallback : W → Bool
  | p (u 1) _ | p (u 2) (p _ (u _))
  | p (u 3) (p (p _ (u _)) (p _ (p _ (u _)))) | p (u 4) _
  | p (u 5) (p (p _ (u _)) (p _ (u _))) | p (u 6) (u _)
  | p (u 7) (p _ (u _)) | p (u 8) (p (p _ (u _)) _)
  | p (u 9) (p (p _ (p _ (u _))) (p (u _) _))
  | p (u 10) (p _ (u _)) => false
  | _ => true
theorem fallback_eq (e : W) (h : fallback e = true) (A : Lang) (d : Bool)
    (g : Nat) (x : W) : run g d e A x = table g d e A x := by
  unfold run
  simp only [body]; split <;> first | rfl | cases h
theorem fallback_clocked (e : W) (h : fallback e = true) : Clocked true e := by
  unfold Clocked
  simp only [fallback_eq e h]
  exact packet_time e

/-- The Boolean records whether choice may be enabled. A false child runs
in deterministic mode even under an existential caller. No semantic
simulation predicate occurs in the grammar. -/
inductive Fragment : Bool → W → Prop where
  | table {m} (e : W) : fallback e = true → Fragment m e
  | query {m} (v : W) : Fragment m (p (u 1) v)
  | det {m e} (i : Nat) : Fragment false e → Fragment m (p (u 2) (p e (u i)))
  | inline {m e z} (s : W) (i j : Nat) : Fragment m e → Fragment false z →
      Fragment m (p (u 3) (p (p e (u i)) (p z (p s (u j)))))
  | bounded (v : W) : Fragment false (p (u 4) v)
  | packet {m z} (e : W) (i j : Nat) : Fragment false z →
      Fragment m (p (u 5) (p (p e (u i)) (p z (u j))))
  | pad {m} (a : Nat) : Fragment m (p (u 6) (u a))
  | wrap (s : W) (k : Nat) : Fragment false (p (u 7) (p s (u k)))
  | fixed {m e} (j a : Nat) : Fragment false e → Fragment m (p (u 8) (p (p e (u j)) (u a)))
  | index {m e} (j a : Nat) : Fragment false e →
      Fragment m (p (u 8) (p (p e (u j)) (p (u 0) (u a))))
  | exceptions {m e} (s : W) (j b : Nat) (t : W) : Fragment m e →
      Fragment m (p (u 9) (p (p e (p s (u j))) (p (u b) t)))
  | empty {m e} (i : Nat) : Fragment m e → Fragment m (p (u 10) (p e (u i)))

theorem fragment_clocked {m : Bool} (e : W) (h : Fragment m e) : Clocked m e := by
  induction h with
  | table e h => exact (fallback_clocked e h).mask _
  | query v => exact (clocked_query v).mask _
  | det i _ h => exact (clocked_det h i).mask _
  | inline s i j _ _ h f => exact clocked_join h f s i j
  | bounded _ => exact run_decider (constDec false)
  | packet e i j _ h => exact (clocked_packet h e i j).mask _
  | pad a => exact (clocked_pad a).mask _
  | wrap s k =>
    unfold Clocked
    have a := run_decider (constDec false)
    convert a using 1
  | fixed j a _ h => exact (clocked_outer h j a).mask _
  | index j a _ h => exact (clocked_index h j a).mask _
  | exceptions s j b t _ h => exact clocked_exceptions h s j b t
  | empty i _ h => exact clocked_empty h i

theorem fragment_compiler (e : W) (h : Fragment true e) : Supports e :=
  (fragment_clocked e h).supports

theorem compiled_form {m : Bool} {n : Nat} (M : Machine n) : Fragment m (image M) := by
  have h := first M 0 (boot_pos _)
  change l (image M) = p (u 3) (p (u 1) (u 0)) at h
  cases e : image M with
  | u i => exact .table _ rfl
  | p a b =>
    rw [e] at h; change a=_ at h; subst a
    exact .table _ rfl

def CompiledTime (A : Lang) (d : Bool) : Class := fun L =>
  ∃ e k, Fragment d e ∧ ∀ x, run (sz x^k) d e A x = L x
theorem fragment_classes (A : Lang) (d : Bool) :
    CompiledTime A d = Standard A d := by
  funext L; apply propext; constructor
  · rintro ⟨e,k,h,a⟩
    obtain ⟨n,M,m,f⟩ := (fragment_clocked e h).invoke ident (powerSize k) queryQ
    have bit : modeBit d d = d := by cases d <;> rfl
    exact ⟨n,M,m,fun x => (f A d x).trans (congrArg some (by dsimp only; rw [bit]; exact a x))⟩
  · rintro ⟨n,M,k,h⟩
    exact ⟨image M,expand n k,compiled_form M,fun x => compile_uniform M k A d x _ (h x)⟩
theorem fragment_uniform (F : Lang → Bool → Lang) :
    (∃ e k, Fragment true e ∧ ∀ A d x, run (sz x^k) d e A x = F A d x) ↔ TapeUniform F := by
  constructor
  · rintro ⟨e,k,h,v⟩
    obtain ⟨n,M,m,f⟩ := fragment_compiler e h k
    exact ⟨n,M,m,fun A d x => (f A d x).trans (congrArg some (v A d x))⟩
  · rintro ⟨n,M,k,h⟩
    exact ⟨image M,expand n k,compiled_form M,
      fun A d x => compile_uniform M k A d x _ (h A d x)⟩
#print axioms fragment_clocked
#print axioms fragment_classes
#print axioms fragment_uniform
end Cofinal.Tape.TM
