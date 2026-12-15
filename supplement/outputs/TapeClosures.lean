import TapeArithmetic
import OracleSimulation

/-! Polynomial closure proved by compiling a new tape program. A deterministic
supplier is called on the actual query, with its own clock. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false
set_option maxHeartbeats 1200000

def paired : Condition := fun _ x => decide (x=p (l x) (r x))
theorem paired_ok : Decides paired := by
  change Decides (fun A x => paired A x)
  simp only [paired]; exact pairQ
theorem path_det {F : Bool → Fn} {B n : Nat} {A : Lang} {x : W} {b : Bool}
    (h : Path F A false B n x b) (hb : 3 ≤ B) :
    ∃ t ≤ n, Walk paired (F false) A B t x (u b.toNat) := by
  induction h with
  | done t v =>
    exact ⟨0,Nat.zero_le _,.done (by cases v <;> simp [sz] <;> omega) rfl⟩
  | @fork t a b v w b1 _ _ ih _ =>
    obtain ⟨k,hk,q⟩ := ih
    simp only [Bool.false_and,Bool.or_false]
    exact ⟨k+1,Nat.succ_le_succ hk,.more b1 (decide_eq_true rfl) q⟩
theorem computedTable : Decides (fun A x => boundedTable A false x) := by
  have p : Realizes (fun A x => u (boundedTable A false x).toNat) := by
    apply iterateFrom initial_ok paired_ok (universalStep_ok false) 12
    intro A x
    exact path_det (packet_path A false x) ((by decide : 3≤2^12).trans (Nat.pow_le_pow_left (two x) _))
  have h := zeroQ.neg.on p
  convert h using 1
  funext A x; cases boundedTable A false x <;> rfl

def request (e : W) (k : Nat) : Fn := fun _ x => pkt e x (sz x^k)
theorem request_ok (e : W) (k : Nat) : Realizes (request e k) :=
  ((constant e).pair ident).pair (powerSize k)
theorem supplier {F : Lang → Bool → Lang} (h : TapeUniform F) :
    Decides (fun A x => F A false x) := by
  obtain ⟨e,k,he⟩ := (uniform_equivalence F).mpr h
  have u' := computedTable.on (request_ok e k)
  convert u' using 1
  funext A x; exact (he A false x).symm

theorem Realizes.size_bound {f : Fn} (h : Realizes f) :
    ∃ k, ∀ A x, sz (f A x) ≤ sz x^k := by
  obtain ⟨c,k,hc⟩ := h
  refine ⟨3*k,fun A x => ?_⟩
  have h' := (hc A (x,u 0)).2
  have s : vol (x,u 0) ≤ sz x^3 :=
    sum_pow (two x) (by rw [Nat.pow_one]) (by rw [Nat.pow_one]; exact two x)
  exact (Nat.le_add_right _ _).trans (h'.trans (iter_pow s))

theorem Path.increase {F : Bool → Fn} {B n m C : Nat} {A : Lang} {d b : Bool} {x : W}
    (h : Path F A d B n x b) (l : B ≤ C) (k : n ≤ m) : Path F A d C m x b := by
  induction h generalizing m with
  | done _ v => exact .done _ v
  | fork e _ _ j1 j2 =>
    cases m with
    | zero => omega
    | succ m => exact .fork (e.trans l) (j1 (by omega)) (j2 (by omega))
theorem Path.replace {F : Bool → Fn} {B n : Nat} {A : Lang} {d b : Bool} {x : W}
    (D : Lang → Lang) (h : Path F (D A) d B n x b) :
    Path (fun i A => F i (D A)) A d B n x b := by
  induction h with
  | done _ v => exact .done _ v
  | fork e _ _ j1 j2 => exact .fork e j1 j2

theorem packetClosure {I : Fn} {D : Lang → Lang} (hi : Realizes I) (hd : Decides D) :
    TapeUniform (fun A d x => boundedTable (D A) d (I A x)) := by
  obtain ⟨k,hk⟩ := hi.size_bound
  have hv := initial_ok.comp hi
  let G := fun i A => universalStep i (D A)
  suffices ∀ A d x, Path G A d (sz x^(k*12)) (sz x^(k*12))
      (initial A (I A x)) (boundedTable (D A) d (I A x)) by
    obtain ⟨M,m,h⟩ := controller (F:=G) (L:=fun A d x => boundedTable (D A) d (I A x))
      hv (fun b => suppliedStep hd b) (k*12) this
    exact ⟨8,M,m,h⟩
  intro A d x
  have b := iter_pow (n:=12) (hk A x)
  have h := (packet_path (D A) d (I A x)).increase b b
  exact Path.replace (A:=A) D h
theorem run_decider {P : Condition} (h : Decides P) : TapeUniform (fun A _ => P A) := by
  obtain ⟨M,m,h'⟩ := controller (F:=fun _ => (fun _ _ => u 0))
    (L:=fun A _ x => P A x) h.bit (fun _ => constant (u 0)) 1 (fun _ _ _ => .done _ _)
  exact ⟨8,M,m,h'⟩
theorem constDec (b : Bool) : Decides (fun _ _ => b) :=
  ⟨leave b.toNat,1,fun A s => (jump A _ _).weaken (by rw [Nat.pow_one]; have := vol_two s; omega)⟩
theorem uniformGuard {F : Lang → Bool → Lang} {I : Fn} {P : Condition} {D : Lang → Lang}
    (h : TapeUniform F) (hi : Realizes I) (hp : Decides P) (hd : Decides D) :
    TapeUniform (fun A d x => if P A x then F (D A) d (I A x) else false) := by
  obtain ⟨e,k,he⟩ := (uniform_equivalence F).mpr h
  have c := Realizes.cond hp ((request_ok e k).comp hi) (constant (u 0))
  have v := packetClosure c hd
  convert v using 1
  funext A d x
  by_cases p : P A x = true
  · simp only [if_pos p]; exact (he (D A) d (I A x)).symm
  · simp only [if_neg p]; rfl
theorem uniformInline {F G : Lang → Bool → Lang}
    (h : TapeUniform F) (g : TapeUniform G) :
    TapeUniform (fun A d x => F (G A false) d x) :=
  uniformGuard h ident (constDec true) (supplier g)
theorem uniformDet {F : Lang → Bool → Lang} (h : TapeUniform F) :
    TapeUniform (fun A _ => F A false) :=
  run_decider (supplier h)
#print axioms uniformInline
#print axioms uniformDet
def Supports (e : W) := ∀ k : Nat, TapeUniform (fun A d x => run (sz x^k) d e A x)
theorem Supports.standard {e : W} (h : Supports e) (A : Lang) (d : Bool) (k : Nat) :
    Standard A d (fun x => run (sz x^k) d e A x) := by
  obtain ⟨n,M,m,h⟩ := h k
  exact ⟨n,M,m,h A d⟩
theorem Realizes.lt {f g : Fn} (a : Realizes f) (b : Realizes g) :
    Decides (fun A x => decide (num (f A x)<num (g A x))) := by
  have h := (b.lessEq a).neg
  convert h using 1
  funext A x; apply Bool.eq_iff_iff.mpr; simp

theorem pad_ok (i : Nat) : Realizes (fun _ x => pad i x) := by
  have h := ident.pair ((right.add (constant (u 2))).pow i)
  exact h
theorem fixedEq (c : W) : Decides (fun _ x => decide (x=c)) := by
  induction c with
  | u n =>
    have h := pairQ.neg.conj (ident.numIs n)
    convert h using 1
    funext _ x; cases x <;> simp [Cofinal.l,Cofinal.r,num]
  | p a b ia ib =>
    have h := pairQ.conj ((ia.on left).conj (ib.on right))
    convert h using 1
    funext _ x; cases x <;> apply Bool.eq_iff_iff.mpr <;> simp [Cofinal.l,Cofinal.r]
theorem Decides.disj {p q : Condition} (h : Decides p) (e : Decides q) :
    Decides (fun A x => p A x || q A x) := by
  convert (h.neg.conj e.neg).neg using 1
  funext A x; cases p A x <;> cases q A x <;> rfl
theorem exceptions (t : W) : Decides (fun _ x => lookup x t) := by
  induction t with
  | u _ => exact constDec false
  | p a b _ h => exact (fixedEq a).disj h


theorem if_uniform {F G : Lang → Bool → Lang} {P : Condition}
    (hp : Decides P) (f : TapeUniform F) (g : TapeUniform G) :
    TapeUniform (fun A d x => if P A x then F A d x else G A d x) := by
  obtain ⟨e,i,h⟩ := (uniform_equivalence F).mpr f
  obtain ⟨z,j,q⟩ := (uniform_equivalence G).mpr g
  have a := Realizes.cond hp (request_ok e i) (request_ok z j)
  convert packetClosure a queryQ using 1
  funext A d x
  split
  · exact (h A d x).symm
  · exact (q A d x).symm

theorem child_ok (e : W) {a x : Fn} (ha : Realizes a) (hx : Realizes x) :
    Realizes (fun A w => child e (num (a A w)) (x A w)) := by
  have v := (constant e).pair (((constant e).pair (numbered.comp ha)).pair hx)
  exact v.pair ((powerSize 4).comp hx)
end Cofinal.Tape.TM
