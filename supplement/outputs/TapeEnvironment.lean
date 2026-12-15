import TapeCost

/-! Thread the original input through adaptive subcomputations. It is
internal storage, never part of an external query. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false
set_option maxHeartbeats 1400000

abbrev Family := Lang → W → Lang
def Parametric (D : Family) := Decides (fun A w => D A (l w) (r w))
def retain (x : W) (z : W) := if paired nilO z then p x z else z
def lifted (D : Family) (b : Bool) : Fn := fun A w =>
  retain (l w) (universalStep b (D A (l w)) (r w))
theorem retain_ok {f h : Fn} (a : Realizes f) (c : Realizes h) :
    Realizes (fun A x => retain (f A x) (h A x)) :=
  Realizes.cond (paired_ok.on c) (a.pair c) c
theorem lifted_ok {D : Family} (q : Parametric D) (b : Bool) : Realizes (lifted D b) := by
  have z := left.comp (right.comp (right.comp right))
  have d := Decides.on q (left.pair z)
  have r1 := locatedStep (B:=fun A x => D A (l x)) (w:=fun _ x => r x) d right b
  exact retain_ok left r1
theorem retain_pair (x a b : W) : retain x (p a b) = p x (p a b) := by
  unfold retain
  exact if_pos (decide_eq_true rfl)
theorem retainsPath {D : Family} (A : Lang) (x : W) {d b : Bool} {B t : Nat} {z : W}
    (q : Path universalStep (D A x) d B t z b) :
    Path (lifted D) A d (sz x+B) t (retain x z) b := by
  induction q with
  | done n v => exact .done n v
  | fork h _ _ ih1 ih2 =>
    rw [retain_pair]
    exact .fork (Nat.add_le_add_left h _) ih1 ih2

theorem ambientPacket {I : Fn} {D : Family} (hi : Realizes I) (hd : Parametric D) :
    TapeUniform (fun A d x => boundedTable (D A x) d (I A x)) := by
  obtain ⟨k,hk⟩ := hi.size_bound
  have hv := retain_ok ident (initial_ok.comp hi)
  let m := 1+k*12+1
  have hh (A : Lang) (d : Bool) (x : W) :
      Path (lifted D) A d (sz x^m) (sz x^m)
        (retain x (initial A (I A x))) (boundedTable (D A x) d (I A x)) := by
    have b := iter_pow (n:=12) (hk A x)
    have c : sz x+sz (I A x)^12 ≤ sz x^m := sum_pow (two x) (by rw [Nat.pow_one]) b
    exact (retainsPath (D:=D) A x (packet_path (D A x) d (I A x))).increase c (by omega)
  obtain ⟨M,j,h⟩ := controller (F:=lifted D) (L:=fun A d x => boundedTable (D A x) d (I A x))
    hv (lifted_ok hd) m hh
  exact ⟨8,M,j,h⟩

theorem ambientInline {F : Lang → Bool → Lang} {D : Family} {I : Fn}
    (h : TapeUniform F) (hi : Realizes I) (hd : Parametric D) :
    TapeUniform (fun A d x => F (D A x) d (I A x)) := by
  obtain ⟨e,k,he⟩ := (uniform_equivalence F).mpr h
  have q := ambientPacket ((request_ok e k).comp hi) hd
  convert q using 1
  funext A d x; exact (he (D A x) d (I A x)).symm

theorem clipProvider {f : Fn} (hf : Realizes f) :
    Parametric (fun A x => cut (num (f A x)) A) :=
  right.guarded (hf.comp left)

def modeBit (allow d : Bool) := if allow then d else false
def Clocked (allow : Bool) (e : W) :=
  TapeUniform (fun A d x => run (num (l x)) (modeBit allow d) e A (r x))
theorem Clocked.invoke {e : W} {allow : Bool} (h : Clocked allow e) {I G : Fn} {D : Lang → Lang}
    (i : Realizes I) (g : Realizes G) (hd : Decides D) :
    TapeUniform (fun A d x => run (num (G A x)) (modeBit allow d) e (D A) (I A x)) :=
  uniformGuard h (g.pair i) (constDec true) hd
theorem Clocked.supports {e : W} (h : Clocked true e) : Supports e :=
  fun k => h.invoke ident (powerSize k) queryQ
theorem Clocked.det {e : W} (h : Clocked false e) {I G : Fn} (i : Realizes I) (g : Realizes G) :
    Decides (fun A x => run (num (G A x)) false e A (I A x)) :=
  supplier (h.invoke i g queryQ)
theorem Clocked.mask {e : W} (h : Clocked true e) (allow : Bool) : Clocked allow e := by
  cases allow with
  | false => exact uniformDet h
  | true => exact h
theorem packet_time (e : W) :
    TapeUniform (fun A d x => table (num (l x)) d e A (r x)) := by
  have a := ((constant e).pair right).pair (numbered.comp left)
  exact packetClosure a queryQ
theorem clocked_table (a b e : W) : Clocked true (p (p a b) e) := packet_time _
theorem clocked_leaf (n : Nat) : Clocked true (u n) := packet_time _
theorem clocked_query (v : W) : Clocked true (p (u 1) v) := run_decider (right.guarded left)
theorem clocked_pad (i : Nat) : Clocked true (p (u 6) (u i)) :=
  run_decider (((pad_ok i).comp right).guarded left)
#print axioms ambientInline
end Cofinal.Tape.TM
