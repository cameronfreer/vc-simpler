module

public import VCSimpler.ProjectedJoin
public import VCSimpler.DonorRigidity
public import VCSimpler.TerminalCovers

/-! # Receiving a successor request over a cover with a low offset -/

@[expose] public section

namespace VCSimpler.Reading

open Coding Chart

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}}

def Lawful.namedChart {l : M → Stamp} (law : Lawful ξ l) {n} (a : BaseChart n) (xs : Fin n → M)
    (named : Names a xs) : Chart (Fin n) ξ where
  tables := a.val
  legal := a.property
  label := l ∘ xs
  visible _ := law.visible _
  blocks β hb := law.blocks a xs named β hb

theorem receive_over_low {n m k : ℕ} {l s : M → Stamp}
    (rec : Receiver ξ l) (law : Lawful (Order.succ ξ) s) (proj : ∀ x, (s x).project ξ = l x)
    {A : Chart (Fin n) (Order.succ ξ)} {C : Chart (Fin m) (Order.succ ξ)}
    {D : Chart (Fin (n+k)) (Order.succ ξ)} {f : Fin n ↪ Fin m}
    (hc : A.Embeds C f) (hd : A.Embeds D (Fin.castAddEmb k))
    (xs : Fin m → M) (occ : Occurs s C xs)
    (hm : D.tables.MinimalOver (finalTop D.label) (carrier (Fin.castAddEmb k)))
    (full : D.tables.grade (startingMask D.label ξ) ≤ C.tables.grade (startingMask C.label ξ))
    (above : ∀ i ∈ startingMask D.label ξ, (D.label i).offset ξ ≠ ⊤ →
      (D.label i).offset ξ < C.tables.grade (startingMask C.label ξ))
    {x : Fin m} (present : x ∈ startingMask C.label ξ)
    (low : (C.label x).offset ξ < C.tables.grade (startingMask C.label ξ)) :
    ∃ ys : Fin k → M, Occurs s D (Fin.append (xs ∘ f) ys) := by
  let p := indexedPlacement f k
  let u := p.input hc hd
  let G := u.amalgam
  have hl : C.Embeds G (Fin.castAddEmb k) := Placement.embeds_of_exact _ _ _ u.exact_left
  have hr : D.Embeds G (donorInclusion f k) := Placement.embeds_of_exact _ _ _ u.exact_right
  let G₀ := G.project ξ (Order.le_succ ξ)
  have minimal : G₀.tables.MinimalOver (finalTop G₀.label) (Finset.univ.image (Fin.castAdd k)) := by
    rw [G.top_after_projection]
    simpa only [p,indexedPlacement,carrier,Finset.map_eq_image,Fin.coe_castAddEmb,G₀,Chart.project,G,u] using p.minimal_start_of_low hc hd full present low
  obtain ⟨ys,named,labels⟩ := rec.2 _ C.base _ G₀ hl.fits minimal xs occ.1 (fun i => by
    rw [← proj,occ.2,hl.label]; rfl)
  let zs := Fin.append xs ys
  let dx := zs ∘ donorInclusion f k
  have tuple : dx = Fin.append (xs ∘ f) ys := by
    funext i
    induction i using Fin.addCases <;> simp [dx,zs,Function.comp_def,donor_left,donor_right]
  have nameD : Names D.base dx := ((diagram_of_names rec.1 named).2 _ D.base _).mpr hr.fits
  let E := law.namedChart D.base dx nameD
  have projects (i) : (s (zs i)).project ξ = (G.label i).project ξ := (proj _).trans (labels i)
  let B := startingMask G.label ξ
  have masks : startingMask (s ∘ zs) ξ = B := by
    ext i; simp only [B,mem_startingMask,Function.comp_apply,← Stamp.project_eq_none,projects]
  have thisBlock := law.blocks G.base zs named ξ (Order.lt_succ ξ)
  rw [masks] at thisBlock
  have grade : G.tables.grade B = C.tables.grade (startingMask C.label ξ) :=
    (p.grade_start hc hd ξ).trans (max_eq_left full)
  have ix : Fin.castAdd k x ∈ B := mem_startingMask.mpr (hl.label x ▸ mem_startingMask.mp present)
  have lx : (G.label (Fin.castAdd k x)).offset ξ < G.tables.grade B := by simpa only [hl.label,grade,Fin.coe_castAddEmb] using low
  have atx : s (zs (Fin.castAdd k x)) = G.label (Fin.castAdd k x) := by simpa [zs] using (occ.2 x).trans (hl.label x)
  have actual := G.tables.low_forces_row thisBlock ix (atx ▸ lx)
  have expected := G.tables.low_forces_row (G.blocks ξ (Order.lt_succ ξ)) ix lx
  have eq := Chart.rigid_at_cap (D := D) (E := E) rfl
    (fun i => (projects _).trans (congrArg (Stamp.project ξ) (hr.label i).symm)) (V := carrier (Fin.castAddEmb k))
    (by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      change s (dx (Fin.castAdd k j)) = _
      rw [tuple,Fin.append_left]; exact (occ.2 _).trans ((hc.label j).symm.trans (hd.label j)))
    hm full above (by
      intro i hi
      let z := donorInclusion f k i
      have iz : z ∈ B := mem_startingMask.mpr (hr.label i ▸ mem_startingMask.mp hi)
      have he := (actual z iz).trans (expected z iz).symm
      change min ((s (zs z)).offset ξ) _ = min ((D.label i).offset ξ) _
      rw [← grade,hr.label]
      exact he)
  exact ⟨ys,tuple ▸ nameD,fun i => tuple ▸ congrFun eq i⟩

end VCSimpler.Reading
