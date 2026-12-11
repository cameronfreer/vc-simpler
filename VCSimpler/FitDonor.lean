module

public import VCSimpler.UniformProtection
public import VCSimpler.ProjectReceiver
public import VCSimpler.NamedRestriction

/-! # Fitting an arbitrary donor into a minimal extension of a context -/

@[expose] public section

namespace VCSimpler.Chart

variable {n m k : ℕ} {ξ : Ordinal.{0}} {A : Chart (Fin n) ξ}
  {C : Chart (Fin m) ξ} {D : Chart (Fin (n+k)) ξ} {f : Fin n ↪ Fin m}

theorem Embeds.project_embeds {X Y : Type} [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y]
    {c : Chart X ξ} {d : Chart Y ξ} {e : X ↪ Y} (h : c.Embeds d e) {η} (le : η ≤ ξ) :
    (c.project η le).Embeds (d.project η le) e :=
  ⟨h.closed,h.order,h.row,fun i => congrArg (Stamp.project η) (h.label i)⟩

theorem project_appendBlock {X : Type} [DecidableEq X] [Fintype X] (c : Chart X ξ) {r}
    (law : c.tables.Lawful (finalTop c.label) r) :
    (c.appendBlock law).project ξ (Order.le_succ ξ) = c :=
  Chart.ext_tables_label rfl (funext (c.append_project r))

theorem fit_over_context (hc : A.Embeds C f) (hd : A.Embeds D (Fin.castAddEmb k))
    (full : D.tables.grade (finalTop D.label) ≤ C.tables.grade (finalTop C.label))
    (nm : ¬ C.tables.MinimalOver (finalTop C.label) (carrier f))
    (shared : ∀ i ∈ finalTop A.label, D.tables.grade (finalTop D.label) ≤ C.tables.row (finalTop C.label) (f i)) :
    ∃ G : Chart (Fin (m+k)) ξ, C.Embeds G (Fin.castAddEmb k) ∧ D.Embeds G (donorInclusion f k) ∧
      G.tables.MinimalOver (finalTop G.label) (carrier (Fin.castAddEmb k)) := by
  classical
  let p := indexedPlacement f k
  by_cases uniform : ∀ i ∈ finalTop C.label, C.tables.row (finalTop C.label) i = C.tables.grade (finalTop C.label)
  · let u := p.input hc hd
    exact ⟨u.amalgam,Placement.embeds_of_exact _ _ _ u.exact_left,
      Placement.embeds_of_exact _ _ _ u.exact_right,p.uniform_top hc hd full nm uniform⟩
  push Not at uniform
  obtain ⟨x,hx,neq⟩ := uniform
  let B := finalTop C.label
  let T := finalTop D.label
  let R := finalTop A.label
  let c (i) := (C.tables.row B i : ℕ∞)
  let r := c ∘ f
  let v := Fin.append r (fun _ : Fin k => (⊤ : ℕ∞))
  have cLaw : C.tables.Lawful B c := Tables.permitted_lawful C.legal (Or.inl fun _ _ => rfl)
  have rLaw : A.tables.Lawful R r := by
    have hl := C.legal.row_lawful (B := B) ((hc.closed _).mp A.tables.univ_closed)
    change C.tables.Lawful (B ∩ carrier f) c at hl
    rw [show B ∩ carrier f = R.map f from hc.trace_top] at hl
    have law := C.tables.lawful_pullback f hc.fits.closed_image hl
    change hc.fits.subchart.tables.Lawful R r at law
    rwa [hc.fits.subchart_tables] at law
  have trace := hd.trace_top
  have vLaw : D.tables.Lawful (T ∩ carrier (Fin.castAddEmb k)) v := by
    rw [trace,Finset.map_eq_image]
    apply hd.fits.lawful_image
    simpa [Function.comp_def,v] using rLaw
  have compat : ∀ i ∈ T ∩ carrier (Fin.castAddEmb k), (D.tables.grade T : ℕ∞) = min (v i) (D.tables.grade T) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp (trace ▸ hi)
    exact (min_eq_right (by simpa [v,r,c,B,T] using ENat.natCast_le_natCast.mpr (shared j hj))).symm
  obtain ⟨w,wLaw,agree,_⟩ := Tables.lift_block D.legal ((hd.closed _).mp A.tables.univ_closed) vLaw
    (Or.inr fun _ _ => rfl) compat
  let A' := A.appendBlock rLaw
  let C' := C.appendBlock cLaw
  let D' := D.appendBlock wLaw
  have hc' : A'.Embeds C' f := ⟨hc.closed,hc.order,hc.row,fun i => by
    change (A.label i).or _ = (C.label (f i)).or _
    rw [hc.label]; rfl⟩
  have hd' : A'.Embeds D' (Fin.castAddEmb k) := ⟨hd.closed,hd.order,hd.row,fun i => by
    change (A.label i).or _ = (D.label ((Fin.castAddEmb k) i)).or _
    rw [← hd.label]
    rcases h : A.label i with _ | s
    · have eq := agree _ (trace ▸ Finset.mem_map_of_mem (Fin.castAddEmb k) (mem_finalTop.mpr h))
      have equal : w (Fin.castAdd k i) = r i := by simpa [v] using eq
      simp only [Option.none_or]; exact congrArg (Stamp.depart ξ) equal.symm
    · rfl⟩
  have start {X : Type} [DecidableEq X] [Fintype X] (Q : Chart X ξ) {b}
      (hq : Q.tables.Lawful (finalTop Q.label) b) : startingMask (Q.appendBlock hq).label ξ = finalTop Q.label := by
    rw [← (Q.appendBlock hq).top_after_projection (Order.le_succ ξ),project_appendBlock]
  have grades : D'.tables.grade (startingMask D'.label ξ) ≤ C'.tables.grade (startingMask C'.label ξ) := by
    change D.tables.grade (startingMask (D.appendBlock wLaw).label ξ) ≤ C.tables.grade (startingMask (C.appendBlock cLaw).label ξ)
    rwa [start,start]
  have low : (C'.label x).offset ξ < C'.tables.grade (startingMask C'.label ξ) := by
    change (C.appendLabel c x).offset ξ < C.tables.grade (startingMask (C.appendBlock cLaw).label ξ)
    rw [C.append_offset cLaw hx,start]
    exact ENat.natCast_lt_natCast.mpr (lt_of_le_of_ne (C.tables.row_le_grade hx) neq)
  let u := p.input hc' hd'
  let G := u.amalgam.project ξ (Order.le_succ ξ)
  have hL := (Placement.embeds_of_exact _ _ _ u.exact_left).project_embeds (Order.le_succ ξ)
  have hR := (Placement.embeds_of_exact _ _ _ u.exact_right).project_embeds (Order.le_succ ξ)
  refine ⟨G,C.project_appendBlock cLaw ▸ hL,D.project_appendBlock wLaw ▸ hR,?_⟩
  rw [u.amalgam.top_after_projection]
  exact p.minimal_start_of_low hc' hd' grades (start C cLaw ▸ hx) low

end VCSimpler.Chart
