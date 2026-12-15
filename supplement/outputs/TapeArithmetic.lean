import TapeUniversal

/-! Explicit unary arithmetic for clocks, packet formation and guards.
Intermediate sizes are bounded at each iteration. -/
namespace Cofinal.Tape.TM
open W Letter
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem run_for {P : Condition} {F : Fn} {A : Lang} {B n : Nat} (s : Nat → W)
    (bounds : ∀ i, i ≤ n → sz (s i) ≤ B)
    (advance : ∀ i, i < n → P A (s i)=true ∧ F A (s i) = s (i+1))
    (stop : P A (s n)=false) :
    Walk P F A B n (s 0) (s n) := by
  suffices ∀ i j, i+j=n → Walk P F A B j (s i) (s n) from this 0 n (Nat.zero_add _)
  intro i j
  induction j generalizing i with
  | zero =>
    intro h; rw [Nat.add_zero] at h; subst i; exact .done (bounds _ (Nat.le_refl _)) stop
  | succ j ih =>
    intro h
    obtain ⟨a,b⟩ := advance i (by omega)
    exact .more (bounds i (by omega)) a (b.symm ▸ ih (i+1) (by omega))

def countState (n : Nat) (x : W) := p (u n) x
def countStep (f : Fn) : Fn := fun A x => countState (num (l x)-1) (f A (r x))
theorem countStep_ok {f : Fn} (h : Realizes f) : Realizes (countStep f) :=
  (decr.comp left).pair (h.comp right)

theorem iterateFrom {I H F : Fn} {P : Condition} (hi : Realizes I)
    (hp : Decides P) (hf : Realizes F) (k : Nat)
    (trace : ∀ A x, ∃ n ≤ sz x^k, Walk P F A (sz x^k) n (I A x) (H A x)) :
    Realizes H := by
  obtain ⟨c,j,hc⟩ := hi
  obtain ⟨e,l,he⟩ := hp
  obtain ⟨v,m,hv⟩ := hf
  let u' := k+1+1
  refine ⟨c ;;ₘ cycle (binary e (leave 1) v),j+(u'*(l+m+1)+u')+1,fun A w => ?_⟩
  obtain ⟨x,y⟩ := w
  obtain ⟨n,hn,r⟩ := trace A x
  have s1 := (hc A (x,y)).1
  have s2 := r.execute (he A) (d:=v) (j:=m) (fun w => (hv A w).1) y
  have h1 := vol_two (x,y)
  have h2 : sz x^k+sz y ≤ vol (x,y)^u' :=
    sum_pow h1 (Nat.pow_le_pow_left (Nat.le_add_right ..) _)
      (by rw [Nat.pow_one]; exact Nat.le_add_left ..)
  have h3 : n+1 ≤ vol (x,y)^u' := by
    have := two y; omega
  have m1 := prod_pow (iter_pow (n:=l+m+1) h2) h3
  have m2 := sum_pow h1 (Nat.le_refl (vol (x,y)^j)) m1
  have m3 := r.bound
  exact ⟨(s1.andThen s2).weaken m2,
    ((Nat.add_le_add_right m3 (sz y)).trans h2).trans (grow h1 (by omega))⟩

theorem repeat_ok {I f : Fn} {N : Lang → W → Nat} {s : Lang → W → Nat → W}
    (hi : Realizes I) (hf : Realizes f) (k : Nat)
    (init : ∀ A x, I A x = countState (N A x) (s A x 0))
    (step : ∀ A x i, i < N A x → f A (s A x i) = s A x (i+1))
    (bound : ∀ A x i, i ≤ N A x → sz (countState (N A x-i) (s A x i)) ≤ sz x^k) :
    Realizes (fun A x => s A x (N A x)) := by
  let step0 := countStep f
  suffices Realizes (fun A x => countState 0 (s A x (N A x))) from right.comp this
  apply iterateFrom hi active_ok (countStep_ok hf) k
  intro A x
  let n := N A x
  let z := fun i => countState (n-i) (s A x i)
  have r : Walk active step0 A (sz x^k) n (z 0) (z n) := by
    apply run_for z (bound A x)
    · intro i h
      have h1 : n-i ≠ 0 := by omega
      have h2 : n-i-1=n-(i+1) := by omega
      simp only [z,active,countState,Cofinal.l,Cofinal.r,num,step0,countStep,step A x i h,h2]
      exact ⟨by simp [h1],trivial⟩
    · simp [active,z,countState,Cofinal.l,num]
  have b := bound A x 0 (Nat.zero_le _)
  change n+2+sz (s A x 0) ≤ sz x^k at b
  have t : z 0 = I A x := (init A x).symm
  have endz : z n = countState 0 (s A x n) := by simp [z]
  rw [t,endz] at r
  exact ⟨n,by omega,r⟩

def plusNums : Fn := fun _ x => u (num (r x)+num (l x))
theorem plusNums_ok : Realizes plusNums := by
  let s := fun (_ : Lang) x i => u (num (r x)+i)
  have hi := (numbered.comp left).pair (numbered.comp right)
  apply repeat_ok (N:=fun _ x => num (l x)) (s:=s) hi incr 6
  · intros; rfl
  · intros; rfl
  · intro A x i h
    have h1 := small x; have h2 := small (l x); have h3 := small (r x)
    have e := linear_pow (two x) 2 2 (Nat.le_refl _)
    change 2*sz x+2 ≤ sz x^6 at e
    change num (l x)-i+2+(num (r x)+i+2) ≤ sz x^6
    omega
theorem Realizes.add {f g : Fn} (a : Realizes f) (b : Realizes g) :
    Realizes (fun A x => u (num (f A x)+num (g A x))) :=
  plusNums_ok.comp (b.pair a)
def mulNums : Fn := fun _ x => u (num (l x)*num (r x))
theorem mulNums_ok : Realizes mulNums := by
  let s := fun (_ : Lang) x i => p (u (num (r x))) (u (i*num (r x)))
  have hi := (numbered.comp left).pair ((numbered.comp right).pair (constant (u 0)))
  have h := repeat_ok (N:=fun _ x => num (l x)) (s:=s) hi (left.pair (right.add left)) 8
    (by intro _ x; simp [s,countState])
    (by intro A x i _; simp [s,Cofinal.l,Cofinal.r,num,Nat.succ_mul])
    (by
      intro A x i h
      have h1 := small x; have h2 := small (l x); have h3 := small (r x)
      change i ≤ num (l x) at h
      have hx := two x
      have hv := Nat.mul_le_mul (by omega : i ≤ sz x) (by omega : num (r x) ≤ sz x)
      have hw := Nat.mul_le_mul_right (sz x) hx
      have e : 6*(sz x*sz x) ≤ sz x^8 :=
        prod_pow (const_pow hx 6) (by rw [Nat.pow_two])
      change num (l x)-i+2+(num (r x)+2+(i*num (r x)+2)) ≤ sz x^8
      omega)
  exact right.comp h
theorem Realizes.mul {f g : Fn} (a : Realizes f) (b : Realizes g) :
    Realizes (fun A x => u (num (f A x)*num (g A x))) :=
  mulNums_ok.comp (a.pair b)
theorem Realizes.pow {f : Fn} (a : Realizes f) (n : Nat) :
    Realizes (fun A x => u (num (f A x)^n)) := by
  induction n with
  | zero => simp only [Nat.pow_zero]; exact constant (u 1)
  | succ n ih =>
    simp only [Nat.pow_succ]
    exact ih.mul a
theorem powerSize (n : Nat) : Realizes (fun _ x => u (sz x^n)) := sizeFn.pow n
end Cofinal.Tape.TM
