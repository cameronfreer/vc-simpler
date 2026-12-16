module

public import VCSimpler.FO.AuxiliaryAllSystems

/-! # Realizing a system with a prescribed unused count

At every finite height the elements outside the retained sorts form
an infinite countable set. We can therefore add a countable summand
while fixing every retained element. The resulting presentations agree
on all relations through that height. In their limit exactly the new
summand is unused if the starting model had only named elements.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open scoped Classical ENat

namespace Cofinal

variable {M : Type} [lang.Structure M] [Countable M] (L : Laws M)
  (Y : Type) [Countable Y]

include L in
private theorem fix_retained (h : ℕ) :
    ∃ f : (M ⊕ Y) ≃ M, ∀ x, Retained h x → f (.inl x) = x := by
  let P := {x : M | Retained h x}
  let g : P → M ⊕ Y := fun x => .inl x.val
  have inj : Function.Injective g := Sum.inl_injective.comp Subtype.val_injective
  let Q := Set.range g
  let _ : Infinite ↥(Pᶜ : Set M) := FiniteIso.infinite_free L h
  let u : ↥(Pᶜ : Set M) → ↥(Qᶜ : Set (M ⊕ Y)) := fun x =>
    ⟨.inl x.val,by
      rintro ⟨y,e⟩
      have eq : y.val = x.val := Sum.inl.inj e
      exact x.property (eq ▸ y.property)⟩
  have ui : Function.Injective u := by
    intro x y eq
    exact Subtype.ext (Sum.inl.inj (congrArg (Subtype.val : ↥(Qᶜ : Set (M ⊕ Y)) → _) eq))
  let _ : Infinite ↥(Qᶜ : Set (M ⊕ Y)) := Infinite.of_injective u ui
  obtain ⟨b⟩ : Nonempty (↥(Pᶜ : Set M) ≃ ↥(Qᶜ : Set (M ⊕ Y))) := nonempty_equiv_of_countable
  let f := (Equiv.Set.sumCompl P).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective g inj) b).trans (Equiv.Set.sumCompl Q))
  refine ⟨f.symm,fun x hx => f.symm_apply_eq.mpr ?_⟩
  simp only [f,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_mem (show x ∈ P from hx)]
  rfl

omit [Countable M] in
private theorem raise {x : M} {n i : ℕ} (le : n ≤ i) (hx : Retained n x) :
    Retained i x := by
  rcases hx with o | ⟨k,hk,nd⟩ | ⟨k,hk,v⟩
  · exact .inl o
  · exact .inr (.inl ⟨k,hk.trans_le le,nd⟩)
  · exact .inr (.inr ⟨k,hk.trans_le le,v⟩)

include L in
private theorem add_summand :
    ∃ D : Tower (M ⊕ Y) M, ∀ n x, Retained (n+1) x → D.f n (.inl x) = x := by
  choose f fix using fun n => fix_retained L Y (n+1)
  have same (n i j : ℕ) (hi : n ≤ i) (hj : n ≤ j)
      {k : ℕ} (s : lang.Relations k) (hs : s.val.1 ≤ n+1) (a : Fin k → M ⊕ Y)
      (rel : RelMap s (f i ∘ a)) : RelMap s (f j ∘ a) := by
    have eq : f j ∘ a = f i ∘ a := by
      funext l
      have h : Retained (n+1) (f i (a l)) := FiniteIso.retained_of_rel L s hs _ rel l
      have e : Sum.inl (f i (a l)) = a l :=
        (f i).injective (fix i _ (raise (Nat.succ_le_succ hi) h))
      exact (congrArg (f j) e.symm).trans (fix j _ (raise (Nat.succ_le_succ hj) h))
    rw [eq]
    exact rel
  exact ⟨⟨f,fun n _ s hs a =>
    ⟨same n _ _ (Nat.le_succ n) le_rfl s hs a,same n _ _ le_rfl (Nat.le_succ n) s hs a⟩⟩,fix⟩

/-- The first summand embeds by inclusion, and the second is exactly the unused set. -/
theorem with_unused_embedding (co : L.order.Cofinal) (named : ∀ x : M, ∃ s, InSort s x) :
    ∃ _ : lang.Structure (M ⊕ Y), ∃ R : Laws (M ⊕ Y), R.order.Cofinal ∧
      Exceptional.unused (M ⊕ Y) = Set.range (Sum.inr : Y → M ⊕ Y) ∧
      ∃ e : M ↪[lang] (M ⊕ Y), ∀ x, e x = Sum.inl x := by
  obtain ⟨D,fix⟩ := add_summand L Y
  let _ := D.model
  have left (n) (x : M ⊕ Y) (h : Retained (n+1) (D.f n x)) :
      Sum.inl (D.f n x) = x := (D.f n).injective (fix n _ h)
  refine ⟨D.model,D.laws L,?_,?_,?_⟩
  · intro x hx
    have old := (D.order 0 _).mpr hx
    obtain ⟨i,hi⟩ := co _ old
    refine ⟨i,fun lt => hi ?_⟩
    have b := (D.below i _ _).mpr lt
    have id : D.f i x = D.f 0 x :=
      (congrArg (D.f i) (left 0 x (.inl old)).symm).trans (fix _ _ (.inl old))
    rwa [D.value L i (Nat.le_succ i),id] at b
  · ext x
    constructor
    · intro hx
      cases x with
      | inr y => exact Set.mem_range_self y
      | inl x =>
        obtain ⟨h,ret⟩ := (Exceptional.named_iff x).mp (by
          obtain ⟨s,hs⟩ := named x
          exact fun u => u s hs)
        have k := raise (Nat.le_succ h) ret
        have r : Retained (h+1) (D.f h (.inl x)) := by rw [fix h x k]; exact k
        exact ((Exceptional.named_iff _).mpr ⟨_,D.retained h _ r⟩ hx).elim
    · rintro ⟨y,rfl⟩ s hs
      let n := s.symbol.val.1
      have rel := (D.unary n s.symbol (Nat.le_succ n) (.inr y)).mpr hs
      have bound := FiniteIso.retained_of_rel L s.symbol (Nat.le_succ n) _ rel 0
      cases left n (.inr y) bound
  · refine ⟨{ toEmbedding := Function.Embedding.inl
              map_fun' := fun {_} f => nomatch f
              map_rel' := ?_ }, fun _ => rfl⟩
    intro k s a
    let n := s.val.1
    refine (D.rel_iff n s (Nat.le_succ n) (Sum.inl ∘ a)).symm.trans ?_
    -- A true relation on either side forces every coordinate into the retained sorts.
    constructor
    · intro rel
      have eq : D.f n ∘ (Sum.inl ∘ a) = a := funext fun i =>
        Sum.inl.inj (left n _ (FiniteIso.retained_of_rel L s (Nat.le_succ n) _ rel i))
      rwa [eq] at rel
    · intro rel
      have eq : D.f n ∘ (Sum.inl ∘ a) = a := funext fun i =>
        fix n _ (FiniteIso.retained_of_rel L s (Nat.le_succ n) a rel i)
      rwa [eq]

/-- Keep a countable named cofinal model on the first summand and
make exactly the elements of the second summand unused. -/
theorem with_unused (co : L.order.Cofinal) (named : ∀ x : M, ∃ s, InSort s x) :
    ∃ _ : lang.Structure (M ⊕ Y), ∃ R : Laws (M ⊕ Y), R.order.Cofinal ∧
      Exceptional.unused (M ⊕ Y) = Set.range (Sum.inr : Y → M ⊕ Y) := by
  obtain ⟨J,R,c,eq,_⟩ := with_unused_embedding L Y co named
  exact ⟨J,R,c,eq⟩

end Cofinal

/-- The unused count can be chosen independently of the survivor
system. The value ⊤ denotes countably infinitely many unused elements. -/
theorem realize_system_with_unused_count {X : Type} [Countable X] [DecidableEq X]
    (s : Unsigned.System X) (k : ℕ∞) :
    ∃ (M : Type) (_ : Countable M) (_ : lang.Structure M) (L : Laws M)
      (c : L.order.Cofinal) (p : ℕ → M) (h : MarkedPath p),
      (Exceptional.unused M).encard = k ∧
      Nonempty (Unsigned.System.Iso (Survival.system (l := L) c h) s) := by
  obtain ⟨Y,_,hk⟩ := Set.exists_subset_encard_eq
    (show k ≤ (Set.univ : Set ℕ).encard by
      rw [Set.encard_eq_top_iff.mpr Set.infinite_univ]
      exact le_top)
  obtain ⟨I,L,c,named⟩ := cofinal_model_named
  obtain ⟨J,R,co,eq⟩ := Cofinal.with_unused L Y c named
  have card : (Exceptional.unused (ℕ ⊕ Y)).encard = k := by
    rw [eq,Sum.inr_injective.encard_range]
    exact hk
  let _ : DecidableEq (ℕ ⊕ Y) := fun x y => Classical.propDecidable (x = y)
  obtain ⟨C,keep,A,d,p,h,iso⟩ := R.reduct.realize_system_unused co s
  exact ⟨ℕ ⊕ Y,inferInstance,Construction.Paint.model C,A,d,p,h,keep.trans card,iso⟩

end VCSimpler.FO.Auxiliary
