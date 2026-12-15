import TapeLink

/-! Total simulation, including failure on expiry and the disabled
second successor of a deterministic choice. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

def one (d : Bool) (A : Lang) (next : Nat → W → W → Bool) (a b : W) (j k : Nat) :
    Nat → Bool
  | 0 => false
  | 1 => true
  | 2 => next j b a
  | 3 => next j (p (u k) a) b
  | 4 => next j (r a) (p (l a) b)
  | 5 => next j (l a) (p (r a) b)
  | 6 => next j (p (l b) a) (r b)
  | 7 => next (if l a = u 0 then j else k) a b
  | 8 => next (if A a then j else k) a b
  | 9 => next j a b || (d && next k a b)
  | 10 => next (if a = u 0 then j else k) a b
  | 11 => next j (u (num a - 1)) b
  | 12 => next j (u (num a + 1)) b
  | 13 => next j (p a (l b)) (r b)
  | 14 => next j (r a) b
  | _ => next (if a = p (l a) (r a) then j else k) a b

theorem raw_succ (d : Bool) (e : W) (A : Lang) (t pc : Nat) (a b : W) :
    raw d e A (t+1) pc a b =
      one d A (raw d e A t) a b (num (l (r (fetch pc e)))) (num (r (r (fetch pc e))))
        (num (l (fetch pc e))) := by
  rw [raw]
  generalize num (l (fetch pc e)) = op
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | _+15 => rfl

theorem split_size (x : W) : sz (l x)+sz (r x) ≤ sz x+2 := by
  cases x <;> simp only [l,r,sz] <;> omega

theorem act_ok (M : Machine 8) (A : Lang) (d : Bool) (f : Nat → Nat)
    (N : Nat → W → W → Bool) (a b : W) (j k t G L : Nat)
    (ih : ∀ (i : Nat) (x y : W), sz x+sz y ≤ sz a+sz b+k+2 →
      ∀ w, Represents (regs x y t G).data w → ∀ g, L ≤ g →
        eval M A d g (config (f i) (regs x y t G).data w) = some (N i x y))
    (pc op g : Nat) (v : Store 8) (H : At M pc f (action j k op))
    (rep : Represents (regs a b t G).data v) (hg : L+4*tax a b k ≤ g) :
    eval M A d g (config pc (regs a b t G).data v) = some (one d (cut G A) N a b j k op) := by
  have base : 4 ≤ tax a b k := by unfold tax; omega
  have le : tax a b 0 ≤ tax a b k := by unfold tax; omega
  have step {c : Code} {i m : Nat} {x y : W} (h : At M pc f c)
      (r : Step A c (regs a b t G) i (regs x y t G) m)
      (time : m ≤ tax a b k) (bound : sz x+sz y ≤ sz a+sz b+k+2) :
      eval M A d g (config pc (regs a b t G).data v) = some (N i x y) := by
    obtain ⟨q,w,e,w1,w2⟩ := r M pc f h d v rep g (by omega)
    exact w2.trans (ih i x y bound w w1 q (by omega))
  have proceed {c : Code} {x y : W} {m : Nat} (h : At M pc f (go c j))
      (r : Step A c (regs a b t G) 0 (regs x y t G) m)
      (time : m ≤ tax a b k) (bound : sz x+sz y ≤ sz a+sz b+k+2) :=
    step h (r.route (b:=fun _ => j)) time bound
  have check {c : Code} {m : Nat} (P : Prop) [Decidable P] (h : At M pc f (test c j k))
      (r : Step A c (regs a b t G) (if P then 1 else 0) (regs a b t G) m)
      (time : m ≤ tax a b k) :
      eval M A d g (config pc (regs a b t G).data v) = some (N (if P then j else k) a b) := by
    have e := step h (r.route (b:=fun i => if i=1 then j else k)) time (by omega)
    by_cases p : P <;> simpa [p] using e
  have r1 := split_size a
  have r2 := split_size b
  have r3 := small a
  match op with
  | 0 => exact halt H A d _ v _ (by omega)
  | 1 => exact halt H A d _ v _ (by omega)
  | 2 => exact proceed H (swap_ok A a b t G) le (by omega)
  | 3 => exact proceed H (embed_ok A a b t G k) (Nat.le_refl _) (by simp only [sz]; omega)
  | 4 => exact proceed H (downA_ok A a b t G) le (by simp only [sz]; omega)
  | 5 => exact proceed H (downB_ok A a b t G) le (by simp only [sz]; omega)
  | 6 => exact proceed H (upA_ok A a b t G) le (by simp only [sz]; omega)
  | 7 => exact check (l a=u 0) H (leftZero_ok A a b t G) base
  | 8 =>
    have e := clip_ok A b t G a
    rw [show (cut G A a).toNat = if cut G A a then 1 else 0 by cases cut G A a <;> rfl] at e
    exact check (cut G A a) H e le
  | 9 =>
    cases g with
    | zero => omega
    | succ g =>
      rw [eval,show (config pc (regs a b t G).data v).pc = pc from rfl,firstSlot H]
      have h1 := ih j a b (by omega) v rep g (by omega)
      have h2 := ih k a b (by omega) v rep g (by omega)
      simp only [config] at h1 h2
      simp only [tick,config,h1,h2,one]
      cases d <;> simp
  | 10 => exact check (a=u 0) H (isZero_ok A a b t G) (by omega)
  | 11 => exact proceed H (minus_ok A a b t G) le (by simp only [sz]; omega)
  | 12 => exact proceed H (plus_ok A a b t G) le (by simp only [sz]; omega)
  | 13 => exact proceed H (upB_ok A a b t G) le (by simp only [sz]; omega)
  | 14 => exact proceed H (dropA_ok A a b t G) le (by omega)
  | _+15 => exact check (a=p (l a) (r a)) H (isPair_ok A a b t G) (by omega)

def rate (B : Nat) := 8+200*(B+1)
theorem raw_ok (e : W) (k : Nat) (A : Lang) (d : Bool) (G B t : Nat)
    (q : Nat) (a b : W) (limit : sz a+sz b+(sz e+2)*t ≤ B)
    (v : Store 8) (rep : Represents (regs a b t G).data v)
    (g : Nat) (hg : rate B*(t+1) ≤ g) :
    eval (machine e k) A d g (config (addr e k q) (regs a b t G).data v) =
      some (raw d e (cut G A) t q a b) := by
  induction t generalizing q a b v g with
  | zero =>
    rw [raw]
    exact expired (linked e k q) A d a b G g rep (by unfold rate at hg; omega)
  | succ t ih =>
    rw [Nat.mul_succ] at hg limit
    have h : 8 ≤ rate B := by unfold rate; omega
    obtain ⟨m,w,pc,hm,he,hw,hc⟩ := paid (linked e k q) A d a b t G g rep (by omega)
    have h1 := fetch_le e q
    have h2 := small (fetch q e)
    have h3 := small (r (fetch q e))
    have h4 := small (r (r (fetch q e)))
    rw [hc,raw_succ]
    refine act_ok _ _ _ _ _ _ _ _ _ _ _ (rate B*(t+1)) ?_ _ _ _ _ he hw ?_
    · intro i x y xy z hz g' h'
      exact ih i x y (by omega) z hz g' h'
    · have e1 : 8+4*tax a b (num (r (r (fetch q e)))) ≤ rate B := by
        unfold tax rate; omega
      omega


def space (e : W) (n k : Nat) := n+2+(sz e+2)*n^k
def total (e : W) (k n : Nat) :=
  4*bootCost k n + rate (space e n k)*(n^k+1)
def coeff (e : W) (k : Nat) := 5000+400*sz e+80*k
def degree (e : W) (k : Nat) := coeff e k+(k+1)*2
theorem total_poly (e : W) (k n : Nat) (h : 2 ≤ n) :
    total e k n ≤ n^(degree e k) := by
  let T := n^(k+1)
  have a : n ≤ T := Nat.le_self_pow (by omega) _
  have b : n^k ≤ T := by dsimp only [T]; rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have c : 1 ≤ T := by omega
  have f : space e n k ≤ (sz e+5)*T := by
    have := Nat.mul_le_mul_left (sz e+2) b
    unfold space; rw [Nat.add_mul (sz e) 5]
    simp only [Nat.add_mul] at this ⊢; omega
  have g : rate (space e n k) ≤ (200*sz e+1208)*T := by
    unfold rate; rw [Nat.add_mul,Nat.mul_assoc]
    rw [Nat.add_mul] at f; omega
  have g1 := Nat.mul_le_mul g (by omega : n^k+1 ≤ 2*T)
  have g2 : 4*bootCost k n ≤ (240+80*k)*T := by
    have := Nat.mul_le_mul_left (20*(k+1)+7) b
    unfold bootCost
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at this ⊢
    omega
  have g3 := g2.trans (Nat.le_mul_of_pos_right _ c)
  have h1 : total e k n ≤ coeff e k*(T*T) := by
    unfold total coeff
    rw [← Nat.mul_assoc _ 2 T,Nat.mul_right_comm _ T 2] at g1
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_left_comm _ 2] at g1 g3 ⊢
    omega
  apply h1.trans
  unfold degree
  rw [Nat.pow_add,Nat.pow_mul n (k+1) 2,Nat.pow_two]
  exact Nat.mul_le_mul_right _ ((low _).le.trans (Nat.pow_le_pow_left h _))

theorem table_uniform (e : W) (k : Nat) (A : Lang) (d : Bool) (x : W) (g : Nat)
    (hg : total e k (sz x) ≤ g) :
    eval (machine e k) A d g (start 8 x) =
      some (raw d e (cut (sz x^k) A) (sz x^k) 0 x (u 0)) := by
  unfold total at hg
  obtain ⟨m,w,h1,h2,h3⟩ := boot_ok A x k _ _ _ (prologue e k) d _ (blank_ok x) g (by omega)
  exact h3.trans (raw_ok e k A d _ (space e (sz x) k) _ 0 x (u 0)
    (Nat.le_refl _) w h2 m (by omega))

theorem table_poly (e : W) (k : Nat) :
    ∀ A d x, eval (machine e k) A d (sz x^degree e k) (start 8 x) =
      some (raw d e (cut (sz x^k) A) (sz x^k) 0 x (u 0)) :=
  fun A d x => table_uniform e k A d x _ (total_poly e k _ (two x))
#print axioms table_poly
end Cofinal.Tape.TM
