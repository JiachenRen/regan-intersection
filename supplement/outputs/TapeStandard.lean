import TapeFlat

/-! Final string-language interface. The oracle in this definition is an
arbitrary function on finite strings. A machine can issue malformed queries.
No path is promised a well-formed input or any bound on its chosen strings. -/
namespace Cofinal.Tape
open W
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {n : Nat}

def stringTick (B : StringLang) (s : State n) : Op n → Flow (State n)
  | .ask j k => .step {s with pc := if B s.query then j else k, query := []}
  | op => tick nilO s op

def stringPath (M : Machine n) (B : StringLang) (d : Bool) :
    Nat → State n → Choices → Option Bool
  | 0,_,_ => none
  | t+1,s,c =>
    match stringTick B s (instr M s.pc) with
    | .stop v => some v
    | .step a => stringPath M B d t a c
    | .fork a b => stringPath M B d t (if d && c 0 then b else a) (rest c)

def DecidesStrings (M : Machine n) (B : StringLang) (d : Bool) (c k : Nat) (L : StringLang) :=
  ∀ xs : List Letter,
    (∀ choices, stringPath M B d (c*(xs.length+1)^k) (startString n xs) choices ≠ none) ∧
    (L xs = true ↔ ∃ choices t, stringPath M B d t (startString n xs) choices = some true)

def StringTime (B : StringLang) (d : Bool) (L : StringLang) :=
  ∃ n, ∃ (M : Machine n) (c k : Nat), DecidesStrings M B d c k L

def StringP (B : StringLang) := StringTime B false
def StringNP (B : StringLang) := StringTime B true

theorem branch_encoded (M : Machine n) (A : Lang) (d : Bool) (t : Nat) (s : State n)
    (c : Choices) : stringPath M (answer A) d t s c = follow M A d t s c := by
  induction t generalizing s c with
  | zero => rfl
  | succ t ih =>
    have eq (op : Op n) : stringTick (answer A) s op = tick A s op := by cases op <;> rfl
    rw [stringPath,follow,eq]
    cases tick A s (instr M s.pc)
    · rfl
    · exact ih _ _
    · exact ih _ _

theorem strings_iff_eval (M : Machine n) (A : Lang) (d : Bool) (c k : Nat) (L : StringLang) :
    DecidesStrings M (answer A) d c k L ↔
      ∀ xs : List Letter, eval M A d (c*(xs.length+1)^k) (startString n xs) = some (L xs) := by
  simp only [DecidesStrings,branch_encoded,eval_iff_paths]
  apply forall_congr'
  intro xs
  apply and_congr_right
  intro all
  apply iff_congr Iff.rfl
  let g := c*(xs.length+1)^k
  constructor
  · rintro ⟨z,t,e⟩
    refine ⟨z,?_⟩
    rcases Nat.le_total t g with h|h
    · exact follow_later M A d _ _ e h
    · cases a : follow M A d (c*(xs.length+1)^k) (startString n xs) z with
      | none => exact False.elim (all z a)
      | some v => exact (follow_later M A d _ _ a h).symm.trans e
  · rintro ⟨z,e⟩; exact ⟨z,_,e⟩

theorem string_simulation (e : W) (k : Nat) :
    ∃ (M : Machine 8) (j : Nat), ∀ A d,
      DecidesStrings M (answer A) d 128 j (encodeLang (fun x => run (sz x^k) d e A x)) := by
  obtain ⟨M,j,h⟩ := TM.Strings.all_strings ((all_clocked e).supports k)
  exact ⟨M,j,fun A d => (strings_iff_eval ..).mpr (h A d)⟩

theorem string_compilation (M : Machine n) (c k : Nat) (A : Lang) (d : Bool) (L : Lang)
    (h : DecidesStrings M (answer A) d c k (encodeLang L)) :
    ∀ x, run (sz x^expand n (c+k)) d (image M) A x = L x := by
  intro x
  have v := (strings_iff_eval ..).mp h (spell x)
  rw [encoded] at v
  exact compile_uniform M (c+k) A d x _ (eval_later M A d _ v (tapeBound_le c k x))

theorem time_iff_string_time (A : Lang) (d : Bool) (L : Lang) :
    Time poly A d L ↔ StringTime (answer A) d (encodeLang L) := by
  constructor
  · intro h
    obtain ⟨e,k,he⟩ := (ptime ..).mp h
    obtain ⟨M,j,hj⟩ := string_simulation e k
    have a := hj A d
    rw [show (fun x => run (sz x^k) d e A x) = L from funext he] at a
    exact ⟨8,M,128,j,a⟩
  · rintro ⟨n,M,c,k,h⟩
    exact (ptime ..).mpr ⟨image M,expand n (c+k),string_compilation M c k A d L h⟩

theorem string_uniform (F : Lang → Bool → Lang) :
    (∃ e k, ∀ A d x, run (sz x^k) d e A x = F A d x) ↔
    ∃ n, ∃ (M : Machine n) (c k : Nat), ∀ A d,
      DecidesStrings M (answer A) d c k (encodeLang (F A d)) := by
  constructor
  · rintro ⟨e,k,h⟩
    obtain ⟨M,j,hm⟩ := string_simulation e k
    refine ⟨8,M,128,j,?_⟩
    intro A d
    have a := hm A d
    rw [show (fun x => run (sz x^k) d e A x) = F A d from funext (h A d)] at a
    exact a
  · rintro ⟨n,M,c,k,h⟩
    exact ⟨image M,expand n (c+k),fun A d => string_compilation M c k A d _ (h A d)⟩

theorem universal_string_machine :
    ∃ (M : Machine 8) (j : Nat), ∀ A d,
      DecidesStrings M (answer A) d 128 j (encodeLang (packetRun A d)) := by
  obtain ⟨M,j,h⟩ := TM.Strings.all_strings packet_uniform
  exact ⟨M,j,fun A d => (strings_iff_eval ..).mpr (h A d)⟩

/-- The two reductions and the all-input, all-oracle statement of class
equivalence. There are no simulation, closure or syntax premises. -/
theorem standard_oracle_equivalence :
    (∀ A L, (P A L ↔ StringP (answer A) (encodeLang L)) ∧
      (NP A L ↔ StringNP (answer A) (encodeLang L))) ∧
    (∀ F : Lang → Bool → Lang,
      (∃ e k, ∀ A d x, run (sz x^k) d e A x = F A d x) ↔
      ∃ n, ∃ (M : Machine n) (c k : Nat), ∀ A d,
        DecidesStrings M (answer A) d c k (encodeLang (F A d))) ∧
    (∃ (M : Machine 8) (j : Nat), ∀ A d,
      DecidesStrings M (answer A) d 128 j (encodeLang (packetRun A d))) ∧
    (∀ A s, answer A s = true ↔ ∃ x, s = writeQuery x ∧ A x = true) ∧
    (∀ L s, encodeLang L s = true ↔ ∃ x, s = spell x ∧ L x = true) :=
  ⟨fun A L => ⟨time_iff_string_time A false L,time_iff_string_time A true L⟩,
    string_uniform,universal_string_machine,oracle_semantics,encodeLang_iff⟩

#print axioms string_simulation
#print axioms string_compilation
#print axioms time_iff_string_time
#print axioms string_uniform
#print axioms universal_string_machine
#print axioms standard_oracle_equivalence
end Cofinal.Tape
