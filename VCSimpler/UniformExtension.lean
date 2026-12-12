module

public import VCSimpler.RequestChain

/-! # A one-point extension of any prescribed positive uniform grade -/

@[expose] public section

namespace VCSimpler.Chart

variable {n : ℕ} {ξ : Ordinal.{0}}

def emptyMap (n : ℕ) : Fin 0 ↪ Fin n := ⟨Fin.elim0,Function.injective_of_subsingleton _⟩

theorem fixed_empty_iff (C : Chart (Fin n) ξ) (f : Fin 0 ↪ Fin n) :
    C.Fixed f ↔ C.topGrade = 0 := by
  rw [topGrade,C.tables.grade_eq_zero_iff]
  have e : carrier f = ∅ := by simp [carrier]
  constructor
  · intro h
    exact (h _ (Tables.empty_thin C.legal _) (by simp [e])).symm
  · intro h W hw _
    rw [h] at hw ⊢
    exact Finset.subset_empty.mp (Tables.subset_of_thin C.legal hw)

noncomputable def topPoint (ξ : Ordinal.{0}) (d : ℕ+) : Chart (Fin 1) ξ :=
  (Chart.allTop (⟨Uniform.tables _ d,Uniform.legal d⟩ : BaseChart 1)).promote bot_le

@[simp] theorem topPoint_grade (ξ : Ordinal.{0}) (d : ℕ+) : (topPoint ξ d).topGrade = d.val :=
  Uniform.grade d (B := finalTop (topPoint ξ d).label) ⟨0,mem_finalTop.mpr rfl⟩

theorem topPoint_flat (ξ : Ordinal.{0}) (d : ℕ+) : (topPoint ξ d).Flat := by
  intro i hi
  rw [topPoint_grade]
  change (if i ∈ finalTop (topPoint ξ d).label then d.val else 0) = _
  exact ite_eq_left hi

/-- Protect the fresh singleton. Its grade and uniform row then determine
the top row of the whole extension. Leave the root edge free. -/
theorem uniform_extension (C : Chart (Fin n) ξ) (d : ℕ+) (le : C.topGrade ≤ d.val) :
    ∃ P : Chart (Fin (n+1)) ξ, C.Embeds P (Fin.castAddEmb 1) ∧
      P.label (Fin.last n) = none ∧ P.topGrade = d.val ∧ P.Flat ∧ ¬ P.Fixed (Fin.castAddEmb 1) := by
  let g := Fin.castAddEmb (n := 0) 1
  let Q := topPoint ξ d
  obtain ⟨P,s⟩ := strip (Generic.empty_embeds C (emptyMap n)) (Generic.empty_embeds Q g) False
  have nm : ¬ Q.Fixed g := fun m => d.pos.ne' ((topPoint_grade ξ d).symm.trans ((fixed_empty_iff Q g).mp m))
  have fixed := s.right_min (.inr ⟨le.trans_eq (topPoint_grade ξ d).symm,nm,topPoint_flat ξ d⟩)
  exact ⟨P,s.left,(s.right.label 0).symm,(s.right.fixed_grade fixed).symm.trans (topPoint_grade ξ d),
    (s.right.fixed_flat fixed).mp (topPoint_flat ξ d),s.free id nm⟩

end VCSimpler.Chart
