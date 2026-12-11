module

public import VCSimpler.UniformProtection
public import VCSimpler.NamedCharts
public import VCSimpler.NamedRestriction

/-! # Factoring a closed embedding through a penultimate chart -/

@[expose] public section

namespace VCSimpler.Chart

/-- Put any finite injective tuple at the front of an enumeration of an
entire chain node. -/
theorem enumerate_node {n m : ℕ} (f : Fin n ↪ Fin m) :
    ∃ k, ∃ e : Fin (n+k) ≃ Fin m, ∀ i, e (Fin.castAdd k i) = f i := by
  classical
  let P (x : Fin m) := x ∈ Set.range f
  let k := Fintype.card {x // ¬ P x}
  let e₁ : Fin n ≃ {x // P x} := Equiv.ofInjective f f.injective
  let e₂ : Fin k ≃ {x // ¬ P x} := (Fintype.equivFin _).symm
  exact ⟨k,finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl P)),
    fun i => by simp [e₁,P]⟩

variable {a n : ℕ} {ξ : Ordinal.{0}} {A : Chart (Fin a) ξ}

noncomputable def onto (f : Fin n ↪ Fin n) : Fin n ≃ Fin n :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)

theorem fixed_onto (c : Chart (Fin n) ξ) (f : Fin n ↪ Fin n) : c.Fixed f := by
  have eq : carrier f = Finset.univ := by
    change Finset.univ.map (onto f).toEmbedding = _
    simp
  unfold Fixed
  rw [eq]
  intro W _ h
  simpa using h

theorem Embeds.factor {C : Chart (Fin (n+1)) ξ} {f : Fin a ↪ Fin (n+1)}
    (h : A.Embeds C f) (lt : a < n+1) :
    ∃ (B : Chart (Fin n) ξ) (b : Fin a ↪ Fin n) (t : Fin n ↪ Fin (n+1)),
      b.trans t = f ∧ A.Embeds B b ∧ B.Embeds C t := by
  have root := (h.closed _).mp A.tables.univ_closed
  have proper : carrier f ⊂ Finset.univ := ⟨Finset.subset_univ _,fun sub => by
    have := Finset.card_le_card sub; simp [carrier] at this; omega⟩
  obtain ⟨S,cl,sz,sub⟩ : ∃ S, C.tables.closed S ∧ S.card = n ∧ carrier f ⊆ S := by
    by_cases nz : 1 < n + 1
    · obtain ⟨L,R,_,_,hl,hr,_,sl,sr,co⟩ := C.tables.binary C.tables.univ_closed (by simpa using nz)
      simp only [Finset.card_univ,Fintype.card_fin,Nat.succ.injEq] at sl sr
      exact (co _ root proper).elim (fun le => ⟨_,hl,sl,le⟩) (fun le => ⟨_,hr,sr,le⟩)
    · exact ⟨_,root,by simp; omega,Finset.Subset.refl _⟩
  let e := S.equivFinOfCardEq sz
  let t := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  let b := (f.codRestrict (↑S : Set _) (fun i => sub (Finset.mem_map_of_mem _ (Finset.mem_univ i)))).trans e.toEmbedding
  have eq : b.trans t = f := by
    apply Function.Embedding.ext; intro i
    exact congrArg Subtype.val (e.symm_apply_apply _)
  have hc : C.tables.closed (carrier t) := by
    suffices carrier t = S from this.symm ▸ cl
    ext i
    constructor
    · intro hi
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
      exact (e.symm x).property
    · intro hi
      exact Finset.mem_map.mpr ⟨e ⟨i,hi⟩,Finset.mem_univ _,congrArg Subtype.val (e.symm_apply_apply _)⟩
  rw [← eq] at h
  have ht := C.restrict_embeds t hc
  exact ⟨_,b,t,eq,BaseChart.Fits.embeds_of_labels ((ht.fits.comp_iff b).mp h.fits) h.label,ht⟩

end VCSimpler.Chart
