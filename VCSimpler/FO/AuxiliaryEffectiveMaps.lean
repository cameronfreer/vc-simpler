module

public import VCSimpler.FO.AuxiliaryEffectiveLegalEmbedding
public import VCSimpler.FO.AuxiliaryEffectiveBlockRows

/-! # Coding the S4 transfers and their edge tests -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveMaps

open EffectiveDiagram EffectiveLegal Primrec Encodable

variable {M : Type} {m n k h : ℕ} {e : M ↪ Fin m} {d : List ℕ} {T : EffectiveDiagram.Table}
  {α : Type} [Primcodable α]

abbrev Vec := List ℕ
abbrev Rows := List Vec
abbrev DB := EffectiveDiagram.Table

def vec (e : M ↪ Fin m) (a : Fin k → M) : Vec := List.ofFn (number e ∘ a)

def mat (e : M ↪ Fin m) (a : Family n k M) : Rows := List.ofFn fun i => vec e (a i)

theorem everyVec (sp : Spans e d) (k : ℕ) (P : Vec → Prop) :
    (∀ l ∈ vectors d k, P l) ↔ ∀ a : Fin k → M, P (vec e a) := all_vectors sp k P

theorem someVec (sp : Spans e d) (k : ℕ) (P : Vec → Prop) :
    (∃ l ∈ vectors d k, P l) ↔ ∃ a : Fin k → M, P (vec e a) := by
  constructor
  · rintro ⟨l,hl,p⟩
    obtain ⟨a,rfl⟩ := (vectors_span sp k l).mp hl
    exact ⟨a,p⟩
  · rintro ⟨a,p⟩
    exact ⟨_,(vectors_span sp k _).mpr ⟨a,rfl⟩,p⟩

theorem vec_inj {a b : Fin k → M} : vec e a = vec e b ↔ a = b := by
  refine ⟨fun eq => funext fun i => (number e).injective ?_,congrArg _⟩
  exact congrFun (List.ofFn_injective eq) i

theorem vec_mem (a : Fin k → M) (x : M) :
    number e x ∈ vec e a ↔ x ∈ Set.range a := by
  simp only [vec,List.mem_ofFn', Function.comp_apply,(number e).injective.eq_iff,Set.mem_range]

theorem everyEntry (a : Fin k → M) (P : ℕ → Prop) :
    (∀ x ∈ vec e a, P x) ↔ ∀ i, P (number e (a i)) := by
  simp only [vec,List.mem_ofFn']
  grind

theorem at_vec (a : Fin k → M) (i : Fin k) :
    atSlot (vec e a) i.val = number e (a i) := atSlot_ofFn _ _

theorem flatten_mat (a : Family n (width n) M) :
    (mat e a).flatten = entries e a := by
  unfold entries
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  unfold vec
  apply congrArg List.ofFn
  funext j
  have eq : (⟨i.val * width n + j.val,by
      simpa [finProdFinEquiv,Nat.mul_comm,Nat.add_comm] using
        (finProdFinEquiv (i,j)).isLt⟩ : Fin (n * width n)) = finProdFinEquiv (i,j) := by
    ext
    simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  rw [eq,Equiv.symm_apply_apply]
  rfl

def transferCode (i : ℕ) : Symbol := symbolCode ⟨_,transferSymbol (i+1)⟩

theorem primrec_transferCode : Primrec transferCode := by
  have two : Primrec fun i : ℕ => i+2 := succ.comp succ
  exact Primrec.pair
    (nat_add.comp (nat_add.comp (const 1) (primrec_width.comp succ)) (primrec_width.comp two))
    (Primrec₂.natPair.comp two (const
      (encode (Sum.inr SignedCode.Transition.transport : UnsignedCode.Level ⊕ SignedCode.Transition))))

def move (T : DB) (i z : ℕ) (a y : Vec) :=
  holds T (transferCode i,([z] ++ a) ++ y) = true

theorem move_iff (ht : T ∈ tables h m) (i : ℕ) (z : M) (a : Fin (width (i+1)) → M)
    (y : Fin (width (i+2)) → M) :
    move T i (number e z) (vec e a) (vec e y) ↔
      @transfer M (read (number e) h T).model (i+1) inferInstance z a y := by
  have eq : List.ofFn (number e ∘ transferPack (i+1) z a y) =
      ([number e z] ++ vec e a) ++ vec e y := by
    rw [← List.map_ofFn,transferPack,List.ofFn_fin_append,List.ofFn_fin_append,
      List.map_append,List.map_append,List.map_ofFn,List.map_ofFn,List.map_ofFn]
    rfl
  unfold move
  rw [← eq]
  exact (read_rel _ ht _ _).symm

def edge (T : DB) (i : ℕ) (a : Vec) (t : ℕ) :=
  row T i (List.replicate (i+1) a).flatten t t

theorem edge_iff (ht : T ∈ tables h m) (i : ℕ) (a : Fin (width (i+1)) → M) (t : M) :
    edge T i (vec e a) (number e t) ↔
      @MapClause.EdgeAt M (read (number e) h T).model (i+1) inferInstance a t := by
  have eq := flatten_mat (e := e) (n := i+1) (fun _ => a)
  rw [mat,List.ofFn_const] at eq
  unfold edge
  rw [eq]
  exact read_row ht _ _ _ _

def listed (T : DB) (i : ℕ) (a : Vec) (t : ℕ) :=
  edge T i a t ∧ (∀ x ∈ a, vertex T i x) ∧
  ∀ p ∈ List.range (width (i+1)), ∀ q ∈ List.range (width (i+1)),
    atSlot a p = atSlot a q → p = q

theorem listed_iff (ht : T ∈ tables h m) (i : ℕ) (a : Fin (width (i+1)) → M) (t : M) :
    listed T i (vec e a) (number e t) ↔
      @MapClause.Listed M (read (number e) h T).model (i+1) inferInstance a t := by
  simp only [listed,edge_iff ht,everyEntry,read_vertex ht,all_fin,at_vec,
    (number e).injective.eq_iff,Fin.val_inj,MapClause.Listed]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun f _ _ => f _ _,fun f _ _ h => f h⟩

def constant (z : ℕ) (a : Vec) := ∀ x ∈ a, x = z

theorem constant_iff (z : M) (a : Fin k → M) :
    constant (number e z) (vec e a) ↔ a = fun _ => z := by
  simp only [constant,everyEntry,(number e).injective.eq_iff,funext_iff]

def defined (T : DB) (i z : ℕ) (a y : Vec) := move T i z a y ∧ ¬ constant z y

theorem defined_iff (ht : T ∈ tables h m) (i : ℕ) (z : M) (a : Fin (width (i+1)) → M)
    (y : Fin (width (i+2)) → M) :
    defined T i (number e z) (vec e a) (vec e y) ↔
      @DefinedTransfer M (read (number e) h T).model (i+1) inferInstance z a y := by
  rw [defined,move_iff ht,constant_iff]
  rfl

theorem prMove {t : α → DB} {i z : α → ℕ} {a y : α → Vec}
    (ht : Primrec t) (hi : Primrec i) (hz : Primrec z) (ha : Primrec a) (hy : Primrec y) :
    PrimrecPred fun p => move (t p) (i p) (z p) (a p) (y p) :=
  prEq (prHolds ht (primrec_transferCode.comp hi)
    (list_append.comp (list_append.comp (list_cons.comp hz (const [])) ha) hy)) (const true)

theorem prWidth {i : α → ℕ} (hi : Primrec i) : Primrec fun p => width (i p) :=
  primrec_width.comp hi

theorem prEdge {t : α → DB} {i u : α → ℕ} {a : α → Vec}
    (ht : Primrec t) (hi : Primrec i) (ha : Primrec a) (hu : Primrec u) :
    PrimrecPred fun p => edge (t p) (i p) (a p) (u p) := by
  have rep : Primrec fun p => List.replicate (i p+1) (a p) := by
    apply (list_map (list_range.comp (succ.comp hi)) (to₂ (ha.comp fst))).of_eq
    intro p
    simp
  exact prRows ht hi (list_flatten.comp rep) hu hu

theorem prDefined {t : α → DB} {i z : α → ℕ} {a y : α → Vec}
    (ht : Primrec t) (hi : Primrec i) (hz : Primrec z) (ha : Primrec a) (hy : Primrec y) :
    PrimrecPred fun p => defined (t p) (i p) (z p) (a p) (y p) :=
  (prMove ht hi hz ha hy).and (PrimrecPred.not (allSlots hy (prEq snd (hz.comp fst))))

theorem prListed {t : α → DB} {i u : α → ℕ} {a : α → Vec}
    (ht : Primrec t) (hi : Primrec i) (ha : Primrec a) (hu : Primrec u) :
    PrimrecPred fun p => listed (t p) (i p) (a p) (u p) := by
  unfold listed
  refine (prEdge ht hi ha hu).and ((allSlots ha (pr_vertex (ht.comp fst) (hi.comp fst) snd)).and ?_)
  have w := prRange (prWidth (prSucc hi))
  apply allSlots w
  apply allSlots (w.comp fst)
  exact implies (prEq (prAtSlot (ha.comp (fst.comp fst)) (snd.comp fst))
    (prAtSlot (ha.comp (fst.comp fst)) snd)) (prEq (snd.comp fst) snd)

theorem prAppend {a b : α → Vec} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun p => a p ++ b p := list_append.comp ha hb

theorem prIff {P Q : α → Prop} (p : PrimrecPred P) (q : PrimrecPred Q) :
    PrimrecPred fun x => P x ↔ Q x :=
  ((implies p q).and (implies q p)).of_eq fun _ => iff_iff_implies_and_implies.symm

end VCSimpler.FO.Auxiliary.EffectiveMaps
