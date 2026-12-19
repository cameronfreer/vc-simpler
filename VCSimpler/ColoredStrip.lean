module

public import VCSimpler.ColoredSquare
public import VCSimpler.Strip

/-! # Ordinary amalgamation for named colors

Pull the coloring of the union back along the two placements. No
choice of an enumeration of the palette is needed during pasting.
-/

@[expose] public section

namespace VCSimpler.Chart

variable {X Y : Type} [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y]
  {ξ : Ordinal.{0}}

theorem Embeds.colors {A : Chart X ξ} {B : Chart Y ξ} {f : X ↪ Y}
    (h : A.Embeds B f) {c : Y → ℕ} (law : B.tables.ColorLaw c) :
    A.tables.ColorLaw (c ∘ f) := by
  intro V S cl grade m x hx
  obtain ⟨y,hy,hv,eq⟩ := law ((h.closed V).mp cl) ((h.grade_map S).symm.trans_le grade)
    ((h.minimal_map S V).mpr m) (f x) (Finset.mem_map_of_mem _ hx)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
  exact ⟨i,hi,(Finset.mem_map' f).mp hv,eq⟩

omit [Fintype Y] in
theorem piece_colors {A : Chart X ξ} {f : X ↪ Y} {c : Y → ℕ}
    (law : A.tables.ColorLaw (c ∘ f)) :
    (A.piece f).tables.ColorLaw (c ∘ Subtype.val) := by
  have h := (A.reindex_embeds (ontoCarrier f).symm).colors law
  have e : (c ∘ f) ∘ (ontoCarrier f).symm.toEmbedding = c ∘ Subtype.val := by
    funext i
    exact congrArg (fun t : carrier f => c t.val) ((ontoCarrier f).apply_symm_apply i)
  rw [e] at h
  exact h

variable {a n : ℕ} {A : Chart (Fin a) ξ}
  {C : Chart (Fin n) ξ} {D : Chart (Fin (a+1)) ξ} {f : Fin a ↪ Fin n}

private theorem plain_square (hc : A.Embeds C f) (hd : A.Embeds D (Fin.castAddEmb 1))
    (eq : a+1 = n) (c : Fin (n+1) → ℕ)
    (lc : C.tables.ColorLaw (c ∘ Fin.castAdd 1))
    (rc : D.tables.ColorLaw (c ∘ donorInclusion f 1)) :
    ∃ G : Chart (Fin (n+1)) ξ, C.Embeds G (Fin.castAddEmb 1) ∧
      D.Embeds G (donorInclusion f 1) ∧ G.tables.ColorLaw c ∧
      (∀ β, G.atGrade β = max (C.atGrade β) (D.atGrade β)) ∧
      (G.Fixed (Fin.castAddEmb 1) ↔ D.Fixed (Fin.castAddEmb 1)) ∧
      (G.Fixed (donorInclusion f 1) ↔ C.Fixed f) := by
  let p := indexedPlacement f 1 rfl eq False
  let J := p.join hc hd
  let u := p.input hc hd
  let G := u.labelData.joinWith False False
  have hl := Placement.embeds_of_exact C p.left G (u.selected_exact_left False False)
  have hr := Placement.embeds_of_exact D p.right G (u.selected_exact_right False False)
  have ol : J.overlap = (carrier f).map p.left := p.meet.trans (Finset.map_map ..).symm
  have orr : J.overlap = (carrier (Fin.castAddEmb 1)).map p.right :=
    p.meet.trans ((congrArg carrier p.commute).trans (Finset.map_map ..).symm)
  refine ⟨G,hl,hr,?_,?_,?_,?_⟩
  · exact u.labelData.colorLaw c False False (piece_colors (f := p.left) lc)
      (piece_colors (f := p.right) rc) (fun h => h.elim) (fun h => h.elim)
  · intro β
    exact (J.tables_grade _ _ _).trans
      ((J.tables_grade u.labelData.protection u.labelData.installed.toRows _).symm.trans
        (p.grade_start hc hd β))
  · exact (u.labelData.selected_left False False _ rfl False.elim).trans
      ((or_iff_left id).trans (hr.piece_minimal orr))
  · exact (u.labelData.selected_right False False _ rfl False.elim).trans
      ((or_iff_left id).trans (hl.piece_minimal ol))

theorem plain_strip (hc : A.Embeds C f) (hd : A.Embeds D (Fin.castAddEmb 1))
    (c : Fin (n+1) → ℕ) (lc : C.tables.ColorLaw (c ∘ Fin.castAdd 1))
    (rc : D.tables.ColorLaw (c ∘ donorInclusion f 1)) :
    ∃ G : Chart (Fin (n+1)) ξ, C.Embeds G (Fin.castAddEmb 1) ∧
      D.Embeds G (donorInclusion f 1) ∧ G.tables.ColorLaw c ∧
      (∀ β, G.atGrade β = max (C.atGrade β) (D.atGrade β)) ∧
      (G.Fixed (Fin.castAddEmb 1) ↔ D.Fixed (Fin.castAddEmb 1)) ∧
      (G.Fixed (donorInclusion f 1) ↔ C.Fixed f) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  have le : a ≤ n := by simpa using Fintype.card_le_of_injective _ f.injective
  rcases le.eq_or_lt with rfl | lt
  · let e := onto (donorInclusion f 1)
    let G := D.reindex e.symm
    have hr : D.Embeds G (donorInclusion f 1) := Embeds.inverse e.symm (D.reindex_embeds e.symm)
    have hi : C.Embeds A (onto f).symm.toEmbedding := Embeds.inverse (onto f) hc
    have eq : ((onto f).symm.toEmbedding.trans (Fin.castAddEmb 1)).trans (donorInclusion f 1) =
        Fin.castAddEmb 1 := by
      apply Function.Embedding.ext; intro i
      exact (donor_left ..).trans (congrArg (Fin.castAdd 1) ((onto f).apply_symm_apply i))
    have hl := (hi.comp hd).comp hr
    rw [eq] at hl
    have map : (Fin.castAddEmb 1).trans (donorInclusion f 1) = f.trans (Fin.castAddEmb 1) :=
      Function.Embedding.ext (donor_left f 1)
    refine ⟨G,hl,hr,?_,?_,?_,iff_of_true (G.fixed_onto _) (C.fixed_onto _)⟩
    · have h := (D.reindex_embeds e.symm).colors rc
      have eqc : (c ∘ donorInclusion f 1) ∘ e.symm.toEmbedding = c :=
        funext fun i => congrArg c (e.apply_symm_apply i)
      rw [eqc] at h
      exact h
    · intro β
      exact le_antisymm ((D.reindex_embeds e.symm).atGrade_le β |>.trans (le_max_right ..))
        (max_le (hl.atGrade_le β) (hr.atGrade_le β))
    · have h := hr.fixed_comp (e := Fin.castAddEmb 1)
      rw [map,hl.fixed_comp,and_iff_left (C.fixed_onto f),and_iff_right (G.fixed_onto _)] at h
      exact h
  · cases n with
    | zero => omega
    | succ n =>
    obtain ⟨B,b,t,rfl,hb,ht⟩ := hc.factor lt
    let v := c ∘ donorInclusion t 1
    have ec : v ∘ Fin.castAdd 1 = (c ∘ Fin.castAdd 1) ∘ t :=
      funext fun i => congrArg c (donor_left t 1 i)
    rw [← donor_comp] at rc ⊢
    obtain ⟨E,il,ir,ic,ig,ix,iy⟩ := ih n (Nat.lt_succ_self _) hb v
      (by rw [ec]; exact ht.colors lc) rc
    obtain ⟨G,gl,gr,gc,gg,gx,gy⟩ := plain_square ht il rfl c lc ic
    refine ⟨G,gl,ir.comp gr,gc,?_,gx.trans ix,?_⟩
    · intro β
      rw [gg,ig,← max_assoc,max_eq_left (ht.atGrade_le β)]
    · rw [gr.fixed_comp,gy,iy,ht.fixed_comp]

end VCSimpler.Chart
