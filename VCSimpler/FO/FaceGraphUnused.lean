module

public import VCSimpler.FO.AuxiliaryExceptionLimit
public import Mathlib.ModelTheory.ElementaryMaps

/-! # Changing the unused part of an auxiliary model

At any fixed formula only finitely many levels are visible. A fresh high
node can replace a witness outside the named sorts by a transposition.
Thus both the original model and the model with a new unused summand
have the named part as an elementary substructure.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceGraph

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Exceptional
open scoped Classical

variable {M N : Type} [lang.Structure M] [lang.Structure N]

/-- Every tuple in a true relation lifts to the substructure. -/
def Supported (e : M ↪[lang] N) : Prop :=
  ∀ {k} (s : lang.Relations k) (a : Fin k → N), RelMap s a → ∀ i, a i ∈ Set.range e

theorem Supported.lift {e : M ↪[lang] N} (h : Supported e) {k} (s : lang.Relations k)
    (a : Fin k → N) (ha : RelMap s a) : ∃ b, e ∘ b = a ∧ RelMap s b := by
  choose b hb using h s a ha
  have eq : e ∘ b = a := funext hb
  exact ⟨b,eq,(e.map_rel s b).mp (by rwa [eq])⟩

private def Free (h : ℕ) (x : M) : Prop :=
  ∀ {k} (s : lang.Relations k), s.val.1 ≤ h → ∀ a : Fin k → M, RelMap s a → ∀ i, a i ≠ x

private def Enough (M : Type) [lang.Structure M] : Prop :=
  ∀ h (D : Set M), D.Finite → ∃ x ∉ D, Free h x

private theorem swap_rel {h : ℕ} {x y : N} (hx : Free h x) (hy : Free h y)
    {k} (s : lang.Relations k) (hs : s.val.1 ≤ h) (a : Fin k → N) :
    RelMap s (Equiv.swap x y ∘ a) ↔ RelMap s a := by
  have fix (b : Fin k → N) (r : RelMap s b) : Equiv.swap x y ∘ b = b :=
    funext fun i => Equiv.swap_apply_of_ne_of_ne (hx s hs b r i) (hy s hs b r i)
  constructor
  · intro r
    rw [← fix _ r] at r
    simpa [Function.comp_def] using r
  · intro r
    rwa [fix _ r]

private theorem swap_realize {k} (φ : lang.BoundedFormula Empty k) :
    ∃ h, ∀ m ≥ h, ∀ x y : N, Free m x → Free m y → ∀ a : Fin k → N,
      φ.Realize default (Equiv.swap x y ∘ a) ↔ φ.Realize default a := by
  have term {n} (f : N ≃ N) (a : Fin n → N) (t : lang.Term (Empty ⊕ Fin n)) :
      t.realize (Sum.elim default (f ∘ a)) = f (t.realize (Sum.elim default a)) := by
    cases t with
    | var i => cases i with
      | inl i => exact i.elim
      | inr i => rfl
    | func r _ => exact nomatch r
  induction φ with
  | falsum => exact ⟨0,fun _ _ _ _ _ _ _ => Iff.rfl⟩
  | equal t u =>
    refine ⟨0,fun m _ x y _ _ a => ?_⟩
    simp only [BoundedFormula.Realize,term,Equiv.apply_eq_iff_eq]
  | rel s t =>
    refine ⟨s.val.1,fun m hm x y hx hy a => ?_⟩
    simp only [BoundedFormula.Realize,term]
    exact swap_rel hx hy s hm (fun j => (t j).realize (Sum.elim default a))
  | imp _ _ ih jh =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := jh
    exact ⟨max i j,fun m hm x y hx hy a =>
      imp_congr (hi m ((le_max_left _ _).trans hm) x y hx hy a)
        (hj m ((le_max_right _ _).trans hm) x y hx hy a)⟩
  | all _ ih =>
    obtain ⟨i,hi⟩ := ih
    refine ⟨i,fun m hm x y hx hy a => ?_⟩
    rw [BoundedFormula.realize_all,BoundedFormula.realize_all,(Equiv.swap x y).surjective.forall]
    exact forall_congr' fun z => by rw [← Fin.comp_snoc,hi m hm x y hx hy]

private theorem elementary {e : M ↪[lang] N} (h : Supported e) (many : Enough M) :
    M ≅[lang] N := by
  suffices Nonempty (M ↪ₑ[lang] N) from this.some.elementarilyEquivalent
  refine ⟨e.toElementaryEmbedding ?_⟩
  intro n φ a x hx
  by_cases old : x ∈ Set.range e
  · obtain ⟨b,rfl⟩ := old
    exact ⟨b,hx⟩
  obtain ⟨m,hm⟩ := swap_realize (N := N) φ
  obtain ⟨b,fresh,free⟩ := many m (Set.range a) (Set.finite_range _)
  have fx : Free m x := fun s _ v r i eq => old (eq ▸ h s v r i)
  have fb : Free m (e b) := by
    intro k s hs v r i eq
    obtain ⟨w,rfl,rw⟩ := h.lift s v r
    exact free s hs w rw i (e.injective eq)
  have fix : Equiv.swap x (e b) ∘ (e ∘ a) = e ∘ a :=
    funext fun i => Equiv.swap_apply_of_ne_of_ne
      (fun eq => old ⟨a i,eq⟩) (fun eq => fresh ⟨i,e.injective eq⟩)
  have t := (hm m le_rfl x (e b) fx fb _).mpr hx
  rw [Fin.comp_snoc,fix,Equiv.swap_apply_left] at t
  exact ⟨b,t⟩

private theorem enough_of_nodes {e : M ↪[lang] N} (L : Laws N)
    (h : Supported e) : Enough M := by
  choose z hz using L.marks.nonempty
  have node i := L.marks.typed i _ (hz i)
  choose p hp using fun i => h (SortTag.nodes i).symbol ![z i] (node i) 0
  have eq (i) : e (p i) = z i := hp i
  have index {i j : ℕ} (d : Node j (z i)) : i = j := by
    by_contra ne
    exact L.order.disjoint (.nodes i) (.nodes j) (by simpa using ne) _ (node i) d
  intro n D fin
  have inj : Function.Injective (fun i => p (n+i)) := by
    intro i j hij
    have same : z (n+i) = z (n+j) := (eq _).symm.trans ((congrArg e hij).trans (eq _))
    exact Nat.add_left_cancel (index (j := n+j) (i := n+i) (same.symm ▸ node (n+j)))
  obtain ⟨i,hi⟩ : ∃ i, p (n+i) ∉ D := by
    by_contra! sub
    exact Set.infinite_range_of_injective inj (fin.subset (Set.range_subset_iff.mpr sub))
  refine ⟨_,hi,?_⟩
  intro k s hs a r j he
  have ret := FiniteIso.retained_of_rel L s hs (e ∘ a) ((e.map_rel s a).mpr r) j
  change a j = p (n+i) at he
  rw [Function.comp_apply,he,eq] at ret
  rcases ret with o | ⟨t,lt,d⟩ | ⟨t,_,v⟩
  · exact L.order.disjoint (.nodes (n+i)) .order (by simp) _ (node _) o
  · have := index d
    omega
  · exact L.order.disjoint (.nodes (n+i)) (.vertices t) (by simp) _ (node _) v

open Cardinal
open scoped ENat

/-- Replace the unused set by one of any prescribed finite or infinite
extended count. Both embeddings identify exactly the same named part. -/
theorem replace_unused (A : Laws M) (k : ℕ∞) :
    ∃ (P : Type) (_ : lang.Structure P) (_ : Laws P)
      (N : Type) (_ : lang.Structure N) (_ : Laws N)
      (e : P ↪[lang] M) (f : P ↪[lang] N),
      Supported e ∧ Supported f ∧ #N ≤ #M ∧ (unused N).encard = k := by
  let P := {x : M // x ∉ unused M}
  let _ : lang.Structure P := { RelMap := fun r a => RelMap r (Subtype.val ∘ a) }
  let e : P ↪[lang] M :=
    { toEmbedding := ⟨Subtype.val,Subtype.val_injective⟩
      map_fun' := fun {_} r => nomatch r
      map_rel' := fun _ _ => Iff.rfl }
  have he : Supported e := fun s a ha i =>
    ⟨⟨a i,(named_iff _).mpr ⟨_,FiniteIso.retained_of_rel A s le_rfl a ha i⟩⟩,rfl⟩
  have many := enough_of_nodes A he
  have sat := (model_iff M).mpr A
  have satP : P ⊨ theory := (elementary he many).theory_model_iff.mpr sat
  obtain ⟨Y,_,hk⟩ := Set.exists_subset_encard_eq
    (show k ≤ (Set.univ : Set ℕ).encard by
      rw [Set.encard_eq_top_iff.mpr Set.infinite_univ]
      exact le_top)
  let N := P ⊕ Y
  let _ : lang.Structure N :=
    { RelMap := fun r a => ∃ b, Sum.inl ∘ b = a ∧ RelMap r b }
  let f : P ↪[lang] N :=
    { toEmbedding := Function.Embedding.inl
      map_fun' := fun {_} r => nomatch r
      map_rel' := by
        intro n s a
        change (∃ b, (Sum.inl ∘ b : Fin n → N) = Sum.inl ∘ a ∧ RelMap s b) ↔ RelMap s a
        refine ⟨?_,fun r => ⟨a,rfl,r⟩⟩
        rintro ⟨b,eq,r⟩
        exact (show b = a from funext fun i => Sum.inl.inj (congrFun eq i)) ▸ r }
  have hf : Supported f := by
    intro n s a ha i
    obtain ⟨b,rfl,_⟩ := ha
    exact ⟨b i,rfl⟩
  have satN : N ⊨ theory := (elementary hf many).theory_model_iff.mp satP
  refine ⟨P,_,(model_iff P).mp satP,N,_,(model_iff N).mp satN,e,f,he,hf,?_,?_⟩
  · have := Auxiliary.infinite M sat
    rw [show #N = #P + #Y by simp [N] ]
    exact add_le_of_le (aleph0_le_mk M) (mk_le_of_injective e.injective)
      (mk_le_aleph0.trans (aleph0_le_mk M))
  have eq : unused N = Set.range (Sum.inr : Y → N) := by
    ext x
    constructor
    · intro hx
      cases x with
      | inr y => exact Set.mem_range_self y
      | inl x =>
        apply False.elim
        apply x.property
        intro s hs
        exact hx s ⟨![x],by funext i; fin_cases i; rfl,
          by
            change RelMap s.symbol (Subtype.val ∘ ![x])
            rwa [show Subtype.val ∘ ![x] = ![x.val] by funext i; fin_cases i; rfl]⟩
    · rintro ⟨y,rfl⟩ s hs
      obtain ⟨x,eq⟩ := hf s.symbol _ hs 0
      cases eq
  rw [eq,Sum.inr_injective.encard_range]
  exact hk

end VCSimpler.FO.Auxiliary.FaceGraph
