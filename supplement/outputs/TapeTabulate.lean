import TapeEnumerate

/-! Explicit truth tables. The iteration bounds hold for arbitrary
input predicates. Correctness at a key needs only its own size bound. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 2400000

def cell (x : W) (i : Nat) (s : W) := p x (p (u i) s)
theorem fold_ok {F I N J : Fn} (s : Lang → W → Nat → W)
    (hn : Realizes N) (hj : Realizes J) (hi : Realizes I) (hf : Realizes F)
    (h0 : ∀ A x, I A x = s A x 0)
    (step : ∀ A x i, i < num (N A x) → F A (cell x i (s A x i)) = s A x (i+1))
    (size : ∀ A x i, i ≤ num (N A x) → sz (s A x i) ≤ num (J A x)) :
    Realizes (fun A x => s A x (num (N A x))) := by
  have n := numbered.comp hn
  obtain ⟨k,hk⟩ := (n.pair (ident.pair (n.pair (numbered.comp hj)))).size_bound
  have init := n.pair (ident.pair ((constant (u 0)).pair hi))
  have st := left.pair ((incr.comp (left.comp right)).pair hf)
  have v := repeat_ok (N:=fun A x => num (N A x)) (s:=fun A x i => cell x i (s A x i))
    init st k
    (by intro A x; rw [h0]; rfl)
    (by
      intro A x i h
      change p x (p (u (i+1)) (F A (cell x i (s A x i)))) = _
      rw [step A x i h];rfl)
    (by
      intro A x i h
      have a := size A x i h
      have b := hk A x
      change num (N A x)+2+(sz x+(num (N A x)+2+(num (J A x)+2))) ≤ _ at b
      change i ≤ num (N A x) at h
      change num (N A x)-i+2+(sz x+(i+2+sz (s A x i))) ≤ _
      omega)
  exact right.comp (right.comp v)

def growTable (Q : Lang) : Nat → W
  | 0 => u 0
  | n+1 => if Q (key n) then p (key n) (growTable Q n) else growTable Q n
def volume (n : Nat) := (5*n+4)*n+2
theorem volume_ok {n : Fn} (hn : Realizes n) :
    Realizes (fun B x => u (volume (num (n B x)))) :=
  ((((constant (u 5)).mul hn).add (constant (u 4))).mul hn).add (constant (u 2))
theorem volume_mono {m n : Nat} (h : m ≤ n) : volume m ≤ volume n :=
  Nat.add_le_add_right (Nat.mul_le_mul (by omega) h) _
theorem growTable_sz (Q : Lang) (n : Nat) : sz (growTable Q n) ≤ volume n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have a := key_size n
    have b := Nat.mul_le_mul_right n (by omega : 5*n+4 ≤ 5*(n+1)+4)
    unfold volume at *
    rw [growTable,Nat.mul_succ]
    split
    · rw [sz];omega
    · omega
theorem tabulate {Q : Condition} {N : Fn} (hQ : Decides Q) (hN : Realizes N) :
    Realizes (fun A x => growTable (fun z => Q A (p x z)) (num (N A x))) := by
  have y := key_ok.comp (left.comp right)
  have t := right.comp right
  have f := Realizes.cond (hQ.on (left.pair y)) (y.pair t) t
  apply fold_ok (fun A x i => growTable (fun z => Q A (p x z)) i)
    hN (volume_ok hN) (constant (u 0)) f
  · intros;rfl
  · intros;rfl
  · intro A x i hi
    exact (growTable_sz _ i).trans (volume_mono hi)

def readTable (t : W) : Lang := fun x => lookup x t
theorem readTable_ok {t x : Fn} (ht : Realizes t) (hx : Realizes x) :
    Decides (fun A w => readTable (t A w) (x A w)) := literal_ok.on (hx.pair ht)
theorem read_spec (Q : Lang) (n : Nat) (x : W) :
    readTable (growTable Q n) x = true ↔ Q x = true ∧ ∃ i < n, key i = x := by
  unfold readTable
  induction n with
  | zero => simp [growTable,lookup]
  | succ n ih =>
    have a : (∃ i < n+1, key i = x) ↔ (∃ i < n, key i = x) ∨ key n=x := by
      constructor
      · rintro ⟨i,hi,eq⟩
        by_cases e : i=n
        · exact Or.inr (e ▸ eq)
        · exact Or.inl ⟨i,by omega,eq⟩
      · rintro (⟨i,hi,eq⟩|eq)
        · exact ⟨i,by omega,eq⟩
        · exact ⟨n,Nat.lt_succ_self _,eq⟩
    rw [a,growTable]
    by_cases h : key n=x
    · subst x; cases q : Q (key n) <;> simp [lookup,ih,q]
    · split <;> simp [lookup,ih,h,Ne.symm h]
theorem read_grown (Q : Lang) {n : Nat} (x : W) (b : 4^sz x ≤ n) :
    readTable (growTable Q n) x = Q x := by
  obtain ⟨i,hi,he⟩ := key_cover x
  apply Bool.eq_iff_iff.mpr
  rw [read_spec]; exact ⟨And.left,fun h => ⟨h,i,hi.trans_le b,he⟩⟩
#print axioms read_grown
end Cofinal.Tape.TM.StackVM
