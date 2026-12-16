module

public import VCSimpler.GeneratedDepth

/-! # Copying a point along a closed pair -/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Coding Chart Context

private theorem point_at {n} {ξ : Ordinal.{0}} (C : Chart (Fin n) ξ) (i : Fin n) :
    ∃ (A : Chart (Fin 1) ξ) (e : Fin 1 ↪ Fin n), e 0 = i ∧ A.Embeds C e := by
  let e : Fin 1 ↪ Fin n := ⟨fun _ => i, Function.injective_of_subsingleton _⟩
  have cl : C.tables.closed (carrier e) := by
    rw [show carrier e = {i} by ext j; simp [carrier, e]]
    exact C.tables.singleton_closed i
  exact ⟨_, e, rfl, C.restrict_embeds e cl⟩

/-- Both copies of a singleton determine the pair, even when its top is empty. -/
private theorem protected_pair {ξ : Ordinal.{0}} (A : Chart (Fin 1) ξ) :
    ∃ (P : Chart (Fin 2) ξ) (t : Fin 1 ↪ Fin 2),
      A.Embeds P (Fin.castAddEmb 1) ∧ A.Embeds P t ∧ t 0 = 1 ∧
      P.Fixed (Fin.castAddEmb 1) ∧ P.Fixed t ∧ ∀ β, P.atGrade β = A.atGrade β := by
  let f := emptyMap 1
  let g := Fin.castAddEmb (n := 0) 1
  obtain ⟨P, s⟩ := strip (Generic.empty_embeds A f) (Generic.empty_embeds A g) True
  have flat : A.Flat := by
    intro i hi
    refine le_antisymm (A.tables.row_le_grade hi) (Finset.sup_le fun j _ => ?_)
    rw [Subsingleton.elim j i]
  refine ⟨P, _, s.left, s.right, rfl, s.left_min ?_, s.right_min ?_, fun β =>
    (s.grade β).trans (max_self _)⟩
  · by_cases h : A.topGrade = 0
    · exact .inl ((fixed_empty_iff A g).mpr h)
    · exact .inr ⟨trivial, le_rfl, mt (fixed_empty_iff A f).mp h, flat⟩
  · by_cases h : A.topGrade = 0
    · exact .inl ((fixed_empty_iff A f).mpr h)
    · exact .inr ⟨le_rfl, mt (fixed_empty_iff A g).mp h, flat⟩

/-- Attach a second copy of the given singleton without raising any stage grade. -/
private theorem copy_point {n} {ξ : Ordinal.{0}} {C : Chart (Fin n) ξ}
    {A : Chart (Fin 1) ξ} {e : Fin 1 ↪ Fin n} (a : A.Embeds C e) :
    ∃ (D : Chart (Fin (n+1)) ξ) (P : BaseChart 2) (g : Fin 1 ↪ Fin (n+1)),
      C.Embeds D (Fin.castAddEmb 1) ∧ D.Fixed (Fin.castAddEmb 1) ∧
      (∀ β, D.atGrade β = C.atGrade β) ∧ P.Fits D.base ![Fin.castAdd 1 (e 0), Fin.last n] ∧
      g 0 = Fin.last n ∧ A.Embeds D g ∧ (C.Fixed e → D.Fixed g) := by
  obtain ⟨P, t, left, right, ht, ml, mr, grade⟩ := protected_pair A
  obtain ⟨D, s⟩ := strip a left False
  have last : donorInclusion e 1 1 = Fin.last n := donor_right e 1 0
  refine ⟨D, P.base, _, s.left, s.left_min (.inl ml), ?_, ?_, ?_, right.comp s.right,
    fun m => s.right.fixed_comp.mpr ⟨s.right_min (.inl m), mr⟩⟩
  · intro β
    rw [s.grade, grade, max_eq_left (a.atGrade_le β)]
  · have eq : ⇑(donorInclusion e 1) = ![Fin.castAdd 1 (e 0), Fin.last n] := by
      funext j
      fin_cases j
      · exact donor_left e 1 0
      · exact last
    rw [← eq]
    exact s.right.fits
  · rw [Function.Embedding.trans_apply, ht, last]

/-- A fresh neighbor can carry the same singleton chart and preserve its fixedness. -/
theorem simple_neighbor {n} {ξ : Ordinal.{0}} (C : Chart (Fin n) ξ) (i : Fin n) :
    ∃ (D : Chart (Fin (n+1)) ξ) (P : BaseChart 2),
      C.Embeds D (Fin.castAddEmb 1) ∧ D.Fixed (Fin.castAddEmb 1) ∧
      P.Fits D.base ![Fin.castAdd 1 i, Fin.last n] ∧
      ∀ A : Chart (Fin 1) ξ, ∀ e : Fin 1 ↪ Fin n, e 0 = i → A.Embeds C e →
        ∃ g : Fin 1 ↪ Fin (n+1), g 0 = Fin.last n ∧ A.Embeds D g ∧ (C.Fixed e → D.Fixed g) := by
  obtain ⟨A, e, rfl, a⟩ := point_at C i
  obtain ⟨D, P, g, h, m, _, pair, last, b, fix⟩ := copy_point a
  refine ⟨D, P, h, m, pair, ?_⟩
  intro B t ht bt
  have te : t = e := Function.Embedding.ext fun j => by rw [Subsingleton.elim j 0, ht]
  subst t
  have ba : B = A := Chart.ext_tables_label (bt.tables_eq.trans a.tables_eq.symm)
    (funext fun j => (bt.label j).trans (a.label j).symm)
  subst B
  exact ⟨g, last, b, fix⟩

/-- Two fixed copies of a nonflat chart with the chosen points forming a closed pair.
The second chosen point lies outside the entire first copy. -/
theorem nonflat_neighbor {n} {ξ : Ordinal.{0}} {C : Chart (Fin n) ξ}
    (nf : ¬ C.Flat) (i : Fin n) :
    ∃ (m : ℕ) (G : Chart (Fin m) ξ) (f g : Fin n ↪ Fin m) (P : BaseChart 2),
      C.Embeds G f ∧ C.Embeds G g ∧ G.Fixed f ∧ G.Fixed g ∧
      g i ∉ Chart.carrier f ∧ P.Fits G.base ![f i, g i] := by
  obtain ⟨F, proj, _, x, hx, low⟩ := with_low nf
  obtain ⟨A, e, rfl, a⟩ := point_at F i
  obtain ⟨D, P, t, fd, _, dg, pair, last, b, _⟩ := copy_point a
  -- Glue the second copy of F at the new point, keeping the first copy inside D.
  obtain ⟨m, G, u, g, hd, hg, comm, grade, _, _⟩ := Chart.span b a
  have joined : g (e 0) = u (Fin.last n) := by
    rw [← last]
    exact congrArg (fun k : Fin 1 ↪ Fin m => k 0) comm.symm
  -- Each copy still has full grade, so its low point forces minimality after projection.
  have full : G.atGrade ξ = F.atGrade ξ := by rw [grade, dg, max_self]
  have hf := fd.comp hd
  refine ⟨m, G.project ξ (Order.le_succ ξ), _, g, P,
    proj ▸ hf.project_embeds (Order.le_succ ξ), proj ▸ hg.project_embeds (Order.le_succ ξ),
    ?_, ?_, ?_, ?_⟩
  · unfold Fixed
    rw [G.top_after_projection]
    exact hf.minimal_start_of_low full hx low
  · unfold Fixed
    rw [G.top_after_projection]
    exact hg.minimal_start_of_low full hx low
  · rw [joined]
    intro mem
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp mem
    exact Fin.castSucc_ne_last j (u.injective hj)
  · have eq : ⇑u ∘ ![Fin.castAdd 1 (e 0), Fin.last n] =
        ![((Fin.castAddEmb 1).trans u) (e 0), g (e 0)] := by
      rw [joined]
      funext j
      fin_cases j <;> rfl
    rw [← eq]
    exact (hd.fits.comp_iff _).mpr pair

end VCSimpler.Reading
