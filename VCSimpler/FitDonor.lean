module

public import VCSimpler.Strip
public import VCSimpler.ProjectReceiver
public import VCSimpler.NamedRestriction

/-! # Fitting a one-point donor into a minimal extension of a context -/

@[expose] public section

namespace VCSimpler.Chart

variable {n m : ℕ} {ξ : Ordinal.{0}} {A : Chart (Fin n) ξ}
  {C : Chart (Fin m) ξ} {D : Chart (Fin (n+1)) ξ} {f : Fin n ↪ Fin m}

theorem Embeds.project_embeds {X Y : Type} [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y]
    {c : Chart X ξ} {d : Chart Y ξ} {e : X ↪ Y} (h : c.Embeds d e) {η} (le : η ≤ ξ) :
    (c.project η le).Embeds (d.project η le) e :=
  ⟨h.closed,h.order,h.row,fun i => congrArg (Stamp.project η) (h.label i)⟩

theorem project_appendBlock {X : Type} [DecidableEq X] [Fintype X] (c : Chart X ξ) {r}
    (law : c.tables.Lawful (finalTop c.label) r) :
    (c.appendBlock law).project ξ (Order.le_succ ξ) = c :=
  Chart.ext_tables_label rfl (funext (c.append_project r))

/-- The donor need only agree on the old top points, and either permitted cap works. -/
def Accepts {a b : ℕ} (D : Chart (Fin (a+b)) ξ) (r : Fin a → ℕ∞) : Prop :=
  ∃ e, D.tables.Permitted (finalTop D.label) e ∧
    ∀ i, Fin.castAdd b i ∈ finalTop D.label →
      e (Fin.castAdd b i) = min (r i) (D.topGrade : ℕ∞)

theorem fit_with_cap (hc : A.Embeds C f) (hd : A.Embeds D (Fin.castAddEmb 1))
    (full : D.tables.grade (finalTop D.label) ≤ C.tables.grade (finalTop C.label))
    (nm : ¬ C.tables.MinimalOver (finalTop C.label) (carrier f))
    (shared : Accepts D (fun i => (C.tables.row (finalTop C.label) (f i) : ℕ∞))) :
    ∃ G : Chart (Fin (m+1)) ξ, C.Embeds G (Fin.castAddEmb 1) ∧ D.Embeds G (donorInclusion f 1) ∧
      G.tables.MinimalOver (finalTop G.label) (carrier (Fin.castAddEmb 1)) := by
  classical
  by_cases uniform : ∀ i ∈ finalTop C.label, C.tables.row (finalTop C.label) i = C.tables.grade (finalTop C.label)
  · obtain ⟨G,s⟩ := strip hc hd True
    exact ⟨G,s.left,s.right,s.left_min (.inr ⟨trivial,full,nm,uniform⟩)⟩
  push Not at uniform
  obtain ⟨x,hx,neq⟩ := uniform
  let B := finalTop C.label
  let c (i) := (C.tables.row B i : ℕ∞)
  have law : C.tables.Lawful B c := Tables.permitted_lawful C.legal (Or.inl fun _ _ => rfl)
  let A' := A.appendBlock hc.restrict_top_row
  let C' := C.appendBlock law
  have hc' : A'.Embeds C' f := ⟨hc.closed,hc.order,hc.row,fun i => by
    change (A.label i).or _ = (C.label (f i)).or _
    rw [hc.label]⟩
  have cap : Reading.CapTest (n := n) (k := 1) D A'.label := by
    obtain ⟨e,perm,agree⟩ := shared
    refine ⟨e,perm,fun i hi => ?_⟩
    have top := mem_finalTop.mpr ((hd.label i).trans (mem_finalTop.mp hi))
    erw [A.append_offset hc.restrict_top_row top]
    exact agree i hi
  obtain ⟨D',pr,hd',_⟩ := Reading.lift_indexed (Order.le_succ ξ) A' (D := D) hd.fits
    (fun i => (A.append_project (c ∘ f) i).trans (hd.label i)) (.inr ⟨rfl,cap⟩)
  have start : startingMask C'.label ξ = B := by
    rw [← C'.top_after_projection (Order.le_succ ξ),C.project_appendBlock law]
  have grades : D'.atGrade ξ ≤ C'.atGrade ξ := by
    unfold atGrade
    rw [← D'.top_after_projection (Order.le_succ ξ),start]
    change (D'.project ξ (Order.le_succ ξ)).topGrade ≤ C.topGrade
    rwa [pr]
  have low : (C'.label x).offset ξ < C'.atGrade ξ := by
    unfold atGrade
    rw [start]
    exact (C.append_offset law hx).trans_lt
      (ENat.natCast_lt_natCast.mpr (lt_of_le_of_ne (C.tables.row_le_grade hx) neq))
  obtain ⟨U,s⟩ := strip hc' hd' True
  have hL := s.left.project_embeds (Order.le_succ ξ)
  have hR := s.right.project_embeds (Order.le_succ ξ)
  refine ⟨U.project ξ (Order.le_succ ξ),C.project_appendBlock law ▸ hL,pr ▸ hR,?_⟩
  rw [U.top_after_projection]
  exact s.left.minimal_start_of_low ((s.grade ξ).trans (max_eq_left grades)) (start ▸ hx) low

theorem fit_over_context (hc : A.Embeds C f) (hd : A.Embeds D (Fin.castAddEmb 1))
    (full : D.tables.grade (finalTop D.label) ≤ C.tables.grade (finalTop C.label))
    (nm : ¬ C.tables.MinimalOver (finalTop C.label) (carrier f))
    (shared : ∀ i ∈ finalTop A.label, D.tables.grade (finalTop D.label) ≤ C.tables.row (finalTop C.label) (f i)) :
    ∃ G : Chart (Fin (m+1)) ξ, C.Embeds G (Fin.castAddEmb 1) ∧ D.Embeds G (donorInclusion f 1) ∧
      G.tables.MinimalOver (finalTop G.label) (carrier (Fin.castAddEmb 1)) := by
  apply fit_with_cap hc hd full nm
  refine ⟨_,.inr (fun _ _ => rfl),fun i hi => (min_eq_right ?_).symm⟩
  exact ENat.natCast_le_natCast.mpr (shared i (mem_finalTop.mpr ((hd.label i).trans (mem_finalTop.mp hi))))

end VCSimpler.Chart
