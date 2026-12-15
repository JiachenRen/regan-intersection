import TapeSelector
import TapeCalls

/-! A proof rule for the verifier's call stack. A deterministic call
must return to either continuation, including a negative test.
Only mode-enabled tails may use the physical choice transition. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 2000000

def ret (k : W) (b : Bool) : W :=
  if paired nilO k then p (u 2) (p (u b.toNat) k) else u b.toNat
def ask (o y k : W) := p (u 1) (p (p o y) k)
def enter (m : Bool) (o : W) (g : Nat) (e x k : W) :=
  p (u 0) (p (p (p (u m.toNat) o) (pkt e x g)) k)
def frame (m : Bool) (o : W) (g : Nat) (z : W) :=
  p (p (u m.toNat) o) (p (u g) z)
def modeV (w : W) := decide (num w=1)
theorem modeV_u (m : Bool) : modeV (u m.toNat) = m := by cases m <;> rfl
theorem ret_pair (x k : W) (b : Bool) : ret (p x k) b = p (u 2) (p (u b.toNat) (p x k)) :=
  if_pos (decide_eq_true rfl)
theorem ret_ok {k : Fn} {b : Condition} (hk : Realizes k) (hb : Decides b) :
    Realizes (fun A x => ret (k A x) (b A x)) :=
  Realizes.cond (paired_ok.on hk) ((constant (u 2)).pair (hb.bit.pair hk)) hb.bit
theorem ask_ok {o y k : Fn} (ho : Realizes o) (hy : Realizes y) (hk : Realizes k) :
    Realizes (fun A x => ask (o A x) (y A x) (k A x)) :=
  (constant (u 1)).pair ((ho.pair hy).pair hk)
theorem enter_ok {m : Condition} {o g e x k : Fn} (hm : Decides m) (ho : Realizes o)
    (hg : Realizes g) (he : Realizes e) (hx : Realizes x) (hk : Realizes k) :
    Realizes (fun A w => enter (m A w) (o A w) (num (g A w)) (e A w) (x A w) (k A w)) :=
  (constant (u 0)).pair (((hm.bit.pair ho).pair ((he.pair hx).pair (numbered.comp hg))).pair hk)
theorem frame_ok {m : Condition} {o g z : Fn} (hm : Decides m) (ho : Realizes o)
    (hg : Realizes g) (hz : Realizes z) :
    Realizes (fun A w => frame (m A w) (o A w) (num (g A w)) (z A w)) :=
  (hm.bit.pair ho).pair ((numbered.comp hg).pair hz)

structure World where
  F : Bool → Fn
  A : Lang
  d : Bool
  B : Nat
  N : Nat

def Returns (w : World) (k : W) (m : Bool) (t : Nat) (z : W) (v : Bool) : Prop :=
  ∀ (V : Bool → Bool) (n : Nat), (m = true → ∀ a, V a = a) →
    (∀ a, m = true ∨ a = v → Path w.F w.A w.d w.B n (ret k a) (V a)) →
      Path w.F w.A w.d w.B (t+n) z (V v)

variable {w : World} {k z x y : W} {m v : Bool} {t t' : Nat}
theorem immediate : Returns w k m t (ret k v) v := by
  intro V n _ h; exact (h v (Or.inr rfl)).increase (Nat.le_refl _) (Nat.le_add_left ..)
theorem Returns.extend (a : Returns w k m t z v) (h : t ≤ t') : Returns w k m t' z v := by
  intro V n hm hk
  exact (a V n hm hk).increase (Nat.le_refl _) (Nat.add_le_add_right h _)
theorem Returns.hide (a : Returns w k false t z v) : Returns w k m t z v :=
  fun V n _ hk => a V n (by simp) (fun i h => hk i (Or.inr (by simpa using h)))
theorem Returns.thenDo {j : W} {u' : Bool} (a : Returns w j false t z v)
    (b : Returns w k m t' (ret j v) u') :
    Returns w k m (t+t') z u' := by
  intro V n hm hk
  rw [Nat.add_assoc]
  apply a (fun _ => V u') _ (by simp)
  intro i h
  have e : i=v := by simpa using h
  subst i; exact b V n hm hk
theorem sameStep (b : sz (p x y) ≤ w.B) (e : ∀ i, w.F i w.A (p x y) = z)
    (a : Returns w k m t z v) : Returns w k m (t+1) (p x y) v := by
  intro V n hm hk
  have r (i) : Path w.F w.A w.d w.B (t+n) (w.F i w.A (p x y)) (V v) :=
    e i ▸ a V n hm hk
  have h := Path.fork b (r false) (r true)
  have hv : (V v || (w.d && V v)) = V v := by cases V v <;> simp
  rw [hv] at h
  rw [show t+1+n=t+n+1 by omega]; exact h

theorem branchStep {f : Bool → Bool} (b : sz (p x y) ≤ w.B)
    (a : ∀ i, Returns w k m t (w.F i w.A (p x y)) (f (m && i))) :
    Returns w k m (t+1) (p x y) (f false || ((w.d && m) && f true)) := by
  intro V n hm hk
  have run (i : Bool) := a i V n hm (fun r e => hk r (by
    cases m
    · simp at e; simp [e]
    · exact Or.inl rfl))
  have h := Path.fork b (run false) (run true)
  rw [show t+1+n=t+n+1 by omega]
  have eq : (V (f (m && false)) || (w.d && V (f (m && true)))) =
      V (f false || ((w.d && m) && f true)) := by
    cases m with
    | false => simp only [Bool.false_and,Bool.and_false,Bool.or_false]; cases V (f false) <;> simp
    | true => simp only [hm rfl,Bool.true_and,Bool.and_true]
  rw [eq] at h; exact h

-- One unit of abstract time reserves room for one whole activation.
def envUnit (N : Nat) := 8*N+40
def dataLimit (N : Nat) := (3*N+2)^12
def allowance (N : Nat) := (N+1)*envUnit N + dataLimit N + 10*N+100
def Room (w : World) (k : W) (t : Nat) := sz k+t*allowance w.N ≤ w.B
def charge (g D : Nat) := (g+1)*(D+4)
def deep (b D : Nat) := charge b D+1
theorem Room.less (h : Room w k t) (n : t' ≤ t) : Room w k t' :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ n) _) h
theorem Room.here (h : Room w k (t+1)) (b : sz z ≤ sz k+allowance w.N) : sz z ≤ w.B := by
  unfold Room at h; rw [Nat.succ_mul] at h; omega
theorem Room.push (h : Room w k (t+1)) (b : sz z ≤ allowance w.N) :
    Room w (p z k) t := by
  unfold Room at *; rw [Nat.succ_mul] at h; rw [sz]; omega

theorem charge_mono {g g' D D' : Nat} (a : g ≤ g') (b : D ≤ D') :
    charge g D ≤ charge g' D' := Nat.mul_le_mul (by omega) (by omega)
theorem charge_lt {g g' D : Nat} (a : g < g') :
    charge g D + 1 ≤ charge g' D := by
  have h := charge_mono a (Nat.le_refl D)
  unfold charge at *; rw [Nat.succ_mul (g+1)] at h; omega
theorem charge_join {g t b D : Nat} (a : (t+1)*(b+1) < g) (large : 5*(t+1) ≤ D) :
    charge t (deep b D)+1 ≤ charge g D := by
  have h := Nat.mul_le_mul_right (D+4) a
  unfold deep charge
  rw [Nat.succ_mul,Nat.mul_assoc] at h
  rw [Nat.mul_add (t+1) _ 4, Nat.mul_add (t+1) _ 1,Nat.mul_one,Nat.succ_mul g]
  omega


structure Host (w : World) (g D : Nat) (o : W) (A : Lang) : Prop where
  size : sz o ≤ (w.N+1-g)*envUnit w.N
  large : 5*(w.N+1) ≤ D
  query : ∀ y k, sz y ≤ g → Room w k D →
    Returns w k false D (ask o y k) (A y)

variable {g g' D : Nat} {o : W} {A : Lang}
theorem Host.shrink (h : Host w g D o A) (a : g' ≤ g) : Host w g' D o A :=
  ⟨h.size.trans (Nat.mul_le_mul_right _ (by omega)),h.large,fun y k f => h.query y k (f.trans a)⟩
theorem Host.width (h : Host w g D o A) : sz o ≤ (w.N+1)*envUnit w.N :=
  h.size.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))
theorem Host.grow (h : Host w g D o A) (a : g' < g) (hg : g ≤ w.N)
    (s : sz z ≤ sz o+envUnit w.N) : sz z ≤ (w.N+1-g')*envUnit w.N := by
  have v := Nat.mul_le_mul_right (envUnit w.N) (by omega : w.N+1-g+1 ≤ w.N+1-g')
  rw [Nat.succ_mul] at v; exact s.trans ((Nat.add_le_add_right h.size _).trans v)
theorem deep_ge (b D : Nat) : D ≤ deep b D := by
  unfold deep charge; rw [Nat.succ_mul]; omega

def Works (w : World) (g : Nat) : Prop :=
  ∀ m o D A e x k, Host w g D o A → sz e ≤ w.N → sz x ≤ w.N → Room w k (charge g D) →
    Returns w k m (charge g D) (enter m o g e x k) (run g (w.d && m) e A x)
end Cofinal.Tape.TM.StackVM
