import TapePlain

/-! Class identities on both domains. Separate changes of input and of
query convention avoid any surjectivity assumption on encoded languages. -/
namespace Cofinal.Tape.Port
open W
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {I Q : Type} {A B L : StringLang} {F : Str → Str} {D : Adapter I Q}

def inputOnly (D : Adapter I Q) : Adapter I Enc :=
  ⟨D.startI,.start,D.input,fun _ a => .done (some a) .start,fun _ => .ask true⟩
def queryOnly (D : Adapter I Q) : Adapter Pending Q :=
  ⟨.fresh,D.startQ,
    (fun
      | .fresh => .take fun | some a => .start a | none => .endMark
      | .start a => .done (some a) .fresh
      | _ => .done none .fresh),
    D.send,D.ask⟩

theorem sameRead {i x a j y t} (e : Reads D i x a j y t) :
    Reads (inputOnly D) i x a j y t := by
  induction e with
  | done h => exact .done h
  | take h _ ih => exact .take h ih

theorem sameWrite {a q x r y t} (e : Writes D a q x r y t) :
    Writes (queryOnly D) a q x r y t := by
  induction e with
  | done h => exact .done h
  | more h _ ih => exact .more h ih

theorem sameAsk {q x b t} (e : Asks D B q x b t) : Asks (queryOnly D) B q x b t := by
  induction e with
  | ask h => exact .ask h
  | more h _ ih => exact .more h ih

def inputs (C : Correct D A B F) (S : StringLang) : Correct (inputOnly D) S S F where
  ins := C.ins
  outs x _ y := x = y
  beginInput := C.beginInput
  beginQuery := rfl
  read h := by
    obtain ⟨j,z,t,e,l,h'⟩ := C.read h
    exact ⟨j,z,t,sameRead e,l,h'⟩
  write {x q y} h a := ⟨.start,y++[a],1,.done (b:=some a) rfl,by decide,congrArg (· ++ [a]) h⟩
  reply {x q y} h := by
    dsimp only at h; subst y
    exact ⟨1,by simpa using (Asks.ask (D:=inputOnly D) (q:=q) (x:=x) (B:=S) (valid:=true) rfl),by decide⟩

def queries (C : Correct D A B F) : Correct (queryOnly D) A B id where
  ins x i y := x = y ∧ i = .fresh
  outs := C.outs
  beginInput _ := ⟨rfl,rfl⟩
  beginQuery := C.beginQuery
  read {x i y} h := by
    obtain ⟨rfl,rfl⟩ := h
    cases x <;> exact ⟨_,_,2,.take rfl (.done rfl),by decide,rfl,rfl⟩
  write h a := by
    obtain ⟨r,z,t,e,l,h'⟩ := C.write h a
    exact ⟨r,z,t,sameWrite e,l,h'⟩
  reply h := by
    obtain ⟨t,e,l⟩ := C.reply h
    exact ⟨t,sameAsk e,l⟩

theorem change_query [Small Q] [DecidableEq Q] (C : Correct D A B F)
    {d : Bool} (h : StringTime A d L) : StringTime B d L := by
  obtain ⟨n,M,a,k,h⟩ := h
  obtain ⟨N,f,v⟩ := link (queryOnly D) M
  exact ⟨_,N,6*a,k,decides v d (queries C) h (fun xs => by simp [Nat.mul_assoc])⟩

theorem fixed_word_oracle (A : Lang) (S : StringLang) (d : Bool) :
    StringTime (answer A) d S ↔ Time poly A d (liftLanguage S) := by
  constructor
  · rintro ⟨n,M,a,k,h⟩
    obtain ⟨N,f,v⟩ := link (inputOnly wrap) M
    have le (xs : Str) : 6*(a*((project xs).length+1)^k) ≤ 6*a*(xs.length+1)^k := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (short xs)) _))
    have ok := decides v d (inputs (wrap_ok (answer A)) (answer A)) h le
    apply standard_in_time
    refine ⟨_,N,6*a+k,?_⟩
    intro x
    exact eval_later N A d _ ((strings_iff_eval ..).mp ok (spell x)) (tapeBound_le _ _ x)
  · intro h
    obtain ⟨n,M,a,k,ok⟩ := (time_iff_string_time ..).mp h
    obtain ⟨N,f,v⟩ := link (inputOnly unwrap) M
    have r := decides v d (inputs (unwrap_ok (answer A)) (answer A)) ok (lift_bound a k)
    rw [retraction] at r
    exact ⟨_,N,_,_,r⟩

theorem fixed_string_oracle (B : StringLang) (L : Lang) (d : Bool) :
    Time poly (liftOracle B) d L ↔ StringTime B d (encodeLang L) := by
  rw [time_iff_string_time]
  exact ⟨change_query (unwrap_ok B),change_query (wrap_ok B)⟩

theorem collapse_word (A : Lang) :
    P A = NP A ↔ StringP (answer A) = StringNP (answer A) := by
  constructor
  · intro h
    funext S; apply propext
    exact (fixed_word_oracle A S false).trans
      ((iff_of_eq (congrFun h _)).trans (fixed_word_oracle A S true).symm)
  · intro h
    funext L; apply propext
    exact (time_iff_string_time A false L).trans
      ((iff_of_eq (congrFun h _)).trans (time_iff_string_time A true L).symm)

theorem collapse_string (B : StringLang) :
    StringP B = StringNP B ↔ P (liftOracle B) = NP (liftOracle B) := by
  constructor
  · intro h
    funext L; apply propext
    exact (fixed_string_oracle B L false).trans
      ((iff_of_eq (congrFun h _)).trans (fixed_string_oracle B L true).symm)
  · intro h
    funext S; apply propext
    exact (raw_classes B S false).trans
      ((iff_of_eq (congrFun h _)).trans (raw_classes B S true).symm)

theorem empty_oracle : liftOracle (fun _ => false) = nilO := by
  funext x; simp [liftOracle,framed,nilO]

/-- Direct correspondence in both domains, including all (possibly
nonrecursive) string oracles and languages, and uniform families. -/
theorem multitape_equivalence :
    (∀ (A L : Lang) d, Time poly A d L ↔ StringTime (answer A) d (encodeLang L)) ∧
    (∀ (B S : StringLang) d, StringTime B d S ↔ Time poly (liftOracle B) d (liftLanguage S)) ∧
    (∀ A, P A = NP A ↔ StringP (answer A) = StringNP (answer A)) ∧
    (∀ B, StringP B = StringNP B ↔ P (liftOracle B) = NP (liftOracle B)) ∧
    (∀ F : Lang → Bool → Lang,
      (∃ e k, ∀ A d x, run (sz x^k) d e A x = F A d x) ↔
      ∃ n, ∃ (M : Machine n) (a k : Nat), ∀ A d,
        DecidesStrings M (answer A) d a k (encodeLang (F A d))) ∧
    (∀ F : StringLang → Bool → StringLang,
      (∃ n, ∃ (M : Machine n) (a k : Nat), ∀ B d, DecidesStrings M B d a k (F B d)) ↔
      ∃ e k, ∀ B d x, run (sz x^k) d e (liftOracle B) x = liftLanguage (F B d) x) :=
  ⟨fun A L d => time_iff_string_time A d L,raw_classes,collapse_word,collapse_string,
    string_uniform,raw_uniform⟩

theorem unrelativized :
    (StringP (fun _ => false) = StringNP (fun _ => false)) ↔ P nilO = NP nilO := by
  rw [collapse_string,empty_oracle]

#print axioms fixed_word_oracle
#print axioms fixed_string_oracle
#print axioms collapse_word
#print axioms collapse_string
#print axioms multitape_equivalence
#print axioms unrelativized

end Cofinal.Tape.Port
