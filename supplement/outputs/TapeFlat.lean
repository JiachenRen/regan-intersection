import TapeStrings

namespace Cofinal.Tape
open W
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4200

abbrev StringLang := List Letter → Bool
def encodeLang (L : Lang) : StringLang := fun s => answer L s.reverse
theorem encodeLang_iff (L : Lang) (s : List Letter) :
    encodeLang L s = true ↔ ∃ x, s = spell x ∧ L x = true := by
  rw [encodeLang,oracle_semantics]
  apply exists_congr; intro x
  rw [← writeQuery_rev]
  exact and_congr ⟨fun h => by simpa using congrArg List.reverse h,fun h => congrArg List.reverse h⟩ Iff.rfl
theorem encoded (L : Lang) (x : W) : encodeLang L (spell x) = L x := by
  rw [encodeLang,writeQuery_rev,canonical_answer]
def startString (n : Nat) (xs : List Letter) : State n := ⟨0,xs,[],fun _ => ⟨[],[]⟩⟩

namespace TM.Strings
open Letter

theorem string_controller {F : Bool → Fn} {I : Fn} {L : Lang → Bool → Lang}
    (start_ok : Realizes I) (next_ok : ∀ b, Realizes (F b)) (k : Nat)
    (paths : ∀ A d x, Path F A d (sz x^k) (sz x^k) (I A x) (L A d x)) :
    ∃ (M : Machine 8) (m : Nat), ∀ A d (xs : List Letter),
      eval M A d (128*(xs.length+1)^m) (startString 8 xs) = some (encodeLang (L A d) xs) := by
  obtain ⟨s,l,hs⟩ := start_ok
  obtain ⟨c,i,hc⟩ := next_ok false
  obtain ⟨v,j,hv⟩ := next_ok true
  let a := k+2+1
  let b := a*i+a*j+1
  let p := 8+(4+b)+1
  let q := p+(k+1+1)
  let r := 4+3*l
  let m := r+q+1
  let code := linkAt validate (stop false) 1 ;;ₘ s ;;ₘ spin c v
  refine ⟨store code,m,fun A d xs => ?_⟩
  have h := stored code
  have n1 : 0 < m := Nat.succ_pos _
  have hlen : xs.length+1 ≤ (xs.length+1)^m := Nat.le_self_pow n1.ne' _
  have htime : 4*(14*xs.length+18)+(xs.length+1)^m ≤ 128*(xs.length+1)^m := by omega
  have emp : Represents (initialBank xs).data (fun _ => ⟨[],[]⟩) := blank_ok (u 0)
  obtain ⟨y,hval,hgood⟩ := validate_ok A xs
  obtain ⟨g,w,hg,hw,e⟩ := hval _ 0 _ h.prev.prev d _ emp (128*(xs.length+1)^m) (by omega)
  have rem : (xs.length+1)^m ≤ g := by omega
  by_cases hy : singleton (parse xs.reverse) = 0
  case neg =>
    have he : singleton (parse xs.reverse)=1 := by
      unfold singleton at hy ⊢; split at hy <;> first | contradiction | rfl
    have no : encodeLang (L A d) xs = false := by
      apply Bool.eq_false_iff.mpr
      intro hacc
      obtain ⟨x,f,_⟩ := (encodeLang_iff ..).mp hacc
      exact hy ((accepted_input _).mpr ⟨x,f⟩)
    rw [he] at e; rw [no]
    exact e.trans (halt h.prev.next A d y w g (by omega))
  have vy := hgood hy
  subst y
  obtain ⟨x,rfl⟩ := (accepted_input _).mp hy
  rw [hy] at e
  rw [encoded]
  rw [spell_length] at rem
  have n := two x
  have base : sz x^k+2 ≤ sz x^a := sum_pow n (Nat.le_refl _) (const_pow n 2)
  have pos : sz x^k+1 ≤ sz x^(k+1+1) := sum_pow n (Nat.le_refl _) (const_pow n 1)
  have us : (sz x^k+2)^i+(sz x^k+2)^j ≤ sz x^b :=
    sum_pow n (iter_pow base) (iter_pow base)
  have uk : unitCost (sz x^k) i j ≤ sz x^p :=
    sum_pow n (const_pow n 8) (prod_pow (const_pow n 4) us)
  have size : sz x+2 ≤ sz x^3 := sum_pow n (by rw [Nat.pow_one]) (by rw [Nat.pow_one]; exact n)
  have init : 4*(sz x+2)^l ≤ sz x^r := prod_pow (const_pow n 4) (iter_pow size)
  have total : 4*(sz x+2)^l+unitCost (sz x^k) i j*(sz x^k+1) ≤ g :=
    (sum_pow n init (prod_pow uk pos)).trans rem
  have st : Step A s (point x) 0 (point (I A x)) ((sz x+2)^l) := (hs A (x,u 0)).1
  obtain ⟨g',z,hm,hz,eq⟩ := st _ _ _ h.next.prev d w hw g (by omega)
  exact e.trans (eq.trans (path_ok i j A d (sz x^k) (fun x => (hc A (x,u 0)).1)
    (fun x => (hv A (x,u 0)).1) h.next.next (paths A d x) z hz g' (by omega)))

theorem all_strings {F : Lang → Bool → Lang} (h : TapeUniform F) :
    ∃ (M : Machine 8) (j : Nat), ∀ A d (xs : List Letter),
      eval M A d (128*(xs.length+1)^j) (startString 8 xs) = some (encodeLang (F A d) xs) := by
  obtain ⟨e,k,t⟩ := (uniform_equivalence F).mpr h
  have q := request_ok e k
  obtain ⟨n,hn⟩ := q.size_bound
  apply string_controller (initial_ok.comp q) universalStep_ok (n*12)
  intro A d x
  rw [← t]
  have b := iter_pow (n:=12) (hn A x)
  exact (packet_path A d (request e k A x)).increase b b

#print axioms all_strings
end TM.Strings
end Cofinal.Tape
