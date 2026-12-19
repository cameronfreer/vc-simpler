module

public import VCSimpler.FO.AuxiliaryTableTheory

/-! # Universal syntax of the S3 table axioms

The permitted tables index a finite disjunction. Each table specifies
one literal for every list of edges and pair of threshold indices.
Thus the existing sentences have quantifier-free matrices.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

variable {α β : Type} {n m : ℕ} {menu : Menu}

/-- Both relabelings in the universal closure preserve quantifier-freeness. -/
theorem universal_of_qf [Finite α] {φ : lang.Formula α} (h : φ.IsQF) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsQF ∧ universal φ = ψ.alls := by
  have h' : (Formula.relabel (Sum.inr : α → Empty ⊕ α) φ).IsQF :=
    h.relabel (Sum.inl ∘ Sum.inr)
  unfold universal Formula.iAlls
  exact ⟨_, _, h'.relabel _, rfl⟩

namespace TableClause

private theorem inf_qf [Finite β] {f : β → lang.Formula α}
    (h : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  simp only [Formula.iInf, BoundedFormula.iInf, List.foldr_map]
  apply List.foldrRecOn
  · exact BoundedFormula.IsQF.top
  · exact fun _ ih i _ => (h i).inf ih

private theorem sup_qf [Finite β] {f : β → lang.Formula α}
    (h : ∀ i, (f i).IsQF) : (Formula.iSup f).IsQF := by
  simp only [Formula.iSup, BoundedFormula.iSup, List.foldr_map]
  apply List.foldrRecOn
  · exact BoundedFormula.isQF_bot
  · exact fun _ ih i _ => (h i).sup ih

theorem light_qf (l : ℕ) (x : Fin m → α) (z : α) : (light l x z).IsQF := by
  unfold light
  refine BoundedFormula.IsQF.inf (inf_qf fun _ => ?_) (inf_qf fun i => inf_qf fun j => ?_)
  · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  · split
    · exact BoundedFormula.IsQF.top
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF

variable [NeZero n]

theorem diagram_qf (q : Table n m) (x : Fin m → α) (t : Fin (n+1) → α) :
    (diagram q x t).IsQF := by
  simp only [diagram]
  refine inf_qf fun a => inf_qf fun i => inf_qf fun j => ?_
  have row : (MatchesRow n (fun r => x ∘ a r) (t i) (t j)).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF
  split
  · exact row
  · exact row.not

theorem check_qf (menu : Menu) (x : Fin m → α) (t : Fin (n+1) → α) :
    (check menu x t).IsQF := by
  unfold check
  refine BoundedFormula.IsQF.imp ((inf_qf fun _ => ?_).inf (light_qf ..))
    (sup_qf fun q => diagram_qf q.val x t)
  exact (BoundedFormula.IsAtomic.rel _ _).isQF

end TableClause

theorem tableTheory_universal {σ : lang.Sentence} (h : σ ∈ tableTheory menu) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsQF ∧ σ = ψ.alls := by
  obtain ⟨n, m, hn, _, rfl⟩ := h
  exact universal_of_qf (TableClause.check_qf ..)

theorem tableTheory_isUniversal {σ : lang.Sentence} (h : σ ∈ tableTheory menu) :
    σ.IsUniversal := by
  have close {k : ℕ} {φ : lang.BoundedFormula Empty k} (u : φ.IsUniversal) :
      φ.alls.IsUniversal := by
    induction k with
    | zero => exact u
    | succ k ih => exact ih u.all
  obtain ⟨_, _, qf, rfl⟩ := tableTheory_universal h
  exact close qf.isUniversal

/-- The table checks need no existential witnesses. -/
theorem tableTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ tableTheory menu) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  obtain ⟨k, ψ, qf, rfl⟩ := tableTheory_universal h
  exact ⟨k, ψ, qf.isExistential, rfl⟩

end VCSimpler.FO.Auxiliary
