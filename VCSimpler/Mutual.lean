module

public import VCSimpler.Span

/-! # A common minimal extension forgets the ordinal labels on its two roots -/

@[expose] public section

namespace VCSimpler.Chart

variable {n m k : ℕ} {ξ : Ordinal.{0}} {C : Chart (Fin n) ξ} {D : Chart (Fin m) ξ}

def Mutual (C : Chart (Fin n) ξ) (D : Chart (Fin m) ξ) : Prop :=
  ∃ (k : ℕ) (G : Chart (Fin k) ξ) (l : Fin n ↪ Fin k) (r : Fin m ↪ Fin k),
    C.Embeds G l ∧ D.Embeds G r ∧ G.Fixed l ∧ G.Fixed r

theorem mutual_over {A : Chart (Fin k) ξ} {f : Fin k ↪ Fin n} {g : Fin k ↪ Fin m}
    (hc : A.Embeds C f) (hd : A.Embeds D g) (mc : C.Fixed f) (md : D.Fixed g) :
    C.Mutual D := by
  obtain ⟨_,G,l,r,hl,hr,_,_,left,right⟩ := span hc hd
  exact ⟨_,G,l,r,hl,hr,left md,right mc⟩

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

/-- A positive uniform chart can be tied to one top point of its grade. -/
theorem mutual_point (flat : C.Flat) {d : ℕ+} (grade : C.topGrade = d.val) :
    C.Mutual (topPoint ξ d) := by
  let f := emptyMap n
  let g := Fin.castAddEmb (n := 0) 1
  let P := topPoint ξ d
  obtain ⟨G,s⟩ := strip (Generic.empty_embeds C f) (Generic.empty_embeds P g) True
  have eq : C.topGrade = P.topGrade := grade.trans (topPoint_grade ξ d).symm
  have nc : ¬ C.Fixed f := fun h => d.pos.ne' (grade.symm.trans ((fixed_empty_iff C f).mp h))
  have np : ¬ P.Fixed g := fun h => d.pos.ne' ((topPoint_grade ξ d).symm.trans ((fixed_empty_iff P g).mp h))
  exact ⟨_,G,_,_,s.left,s.right,s.left_min (.inr ⟨trivial,eq.ge,nc,flat⟩),
    s.right_min (.inr ⟨eq.le,np,topPoint_flat ξ d⟩)⟩

theorem Mutual.trans {E : Chart (Fin k) ξ} (h : C.Mutual E) (t : D.Mutual E) : C.Mutual D := by
  obtain ⟨_,_,_,_,hc,hx,mc,mx⟩ := h
  obtain ⟨_,_,_,_,hd,hy,md,my⟩ := t
  obtain ⟨_,G,_,_,hl,hr,ml,mr⟩ := mutual_over hx hy mx my
  exact ⟨_,G,_,_,hc.comp hl,hd.comp hr,hl.fixed_comp.mpr ⟨ml,mc⟩,hr.fixed_comp.mpr ⟨mr,md⟩⟩

/-- Install the least row as an actual departure block. -/
theorem with_low (h : ¬ C.Flat) :
    ∃ F : Chart (Fin n) (Order.succ ξ), F.project ξ (Order.le_succ ξ) = C ∧
      F.atGrade ξ = C.topGrade ∧
      ∃ x ∈ startingMask F.label ξ, (F.label x).offset ξ < F.atGrade ξ := by
  unfold Flat at h
  push Not at h
  obtain ⟨x,hx,ne⟩ := h
  let v (i) := (C.tables.row (finalTop C.label) i : ℕ∞)
  have law : C.tables.Lawful (finalTop C.label) v :=
    Tables.permitted_lawful C.legal (Or.inl fun _ _ => rfl)
  have eq := C.project_appendBlock law
  have start : startingMask (C.appendBlock law).label ξ = finalTop C.label := by
    rw [← (C.appendBlock law).top_after_projection (Order.le_succ ξ),eq]
  have hg : (C.appendBlock law).atGrade ξ = C.topGrade := by
    unfold atGrade; rw [start]; rfl
  refine ⟨_,eq,hg,x,start.symm ▸ hx,?_⟩
  rw [hg]
  exact (C.append_offset law hx).trans_lt
    (ENat.natCast_lt_natCast.mpr (lt_of_le_of_ne (C.tables.row_le_grade hx) ne))

theorem mutual_nonuniform (hg : C.topGrade = D.topGrade) (hc : ¬ C.Flat) (hd : ¬ D.Flat) :
    C.Mutual D := by
  obtain ⟨F,cf,gf,x,hx,lx⟩ := with_low hc
  obtain ⟨H,dh,gh,y,hy,ly⟩ := with_low hd
  obtain ⟨_,G,l,r,hl,hr,_,grade,_,_⟩ := span (Generic.empty_embeds F (emptyMap n))
    (Generic.empty_embeds H (emptyMap m))
  have eq := gf.trans (hg.trans gh.symm)
  refine ⟨_,G.project ξ (Order.le_succ ξ),l,r,cf ▸ hl.project_embeds (Order.le_succ ξ),
    dh ▸ hr.project_embeds (Order.le_succ ξ),?_,?_⟩
  · unfold Fixed; rw [G.top_after_projection]
    exact hl.minimal_start_of_low ((grade ξ).trans (max_eq_left eq.ge)) hx lx
  · unfold Fixed; rw [G.top_after_projection]
    exact hr.minimal_start_of_low ((grade ξ).trans (max_eq_right eq.le)) hy ly

theorem mutual_of_grade_flat (hg : C.topGrade = D.topGrade) (hf : C.Flat ↔ D.Flat) :
    C.Mutual D := by
  by_cases zero : C.topGrade = 0
  · exact mutual_over (Generic.empty_embeds C (emptyMap n)) (Generic.empty_embeds D (emptyMap m))
      ((fixed_empty_iff ..).mpr zero) ((fixed_empty_iff ..).mpr (hg.symm.trans zero))
  by_cases flat : C.Flat
  · let d : ℕ+ := ⟨_,Nat.pos_of_ne_zero zero⟩
    exact (mutual_point (d := d) flat rfl).trans (mutual_point (hf.mp flat) hg.symm)
  exact mutual_nonuniform hg flat (mt hf.mpr flat)

end VCSimpler.Chart
