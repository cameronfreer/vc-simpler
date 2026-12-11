module

public import VCSimpler.Strip
public import VCSimpler.OnePoint
public import VCSimpler.DonorRigidity
public import VCSimpler.TerminalCovers

/-! # Receiving a successor request over a cover with a low offset -/

@[expose] public section

namespace VCSimpler.Reading

open Coding Chart

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}}

theorem receive_over_low {n m : ℕ} {l s : M → Stamp}
    (rec : Receiver ξ l) (law : Lawful (Order.succ ξ) s) (proj : ∀ x, (s x).project ξ = l x)
    {A : Chart (Fin n) (Order.succ ξ)} {C : Chart (Fin m) (Order.succ ξ)}
    {D : Chart (Fin (n+1)) (Order.succ ξ)} {f : Fin n ↪ Fin m}
    (hc : A.Embeds C f) (hd : A.Embeds D (Fin.castAddEmb 1))
    (xs : Fin m → M) (occ : Occurs s C xs)
    (hm : D.tables.MinimalOver (finalTop D.label) (carrier (Fin.castAddEmb 1)))
    (full : D.tables.grade (startingMask D.label ξ) ≤ C.tables.grade (startingMask C.label ξ))
    (above : ∀ i ∈ startingMask D.label ξ, (D.label i).offset ξ ≠ ⊤ →
      (D.label i).offset ξ < C.tables.grade (startingMask C.label ξ))
    {x : Fin m} (present : x ∈ startingMask C.label ξ)
    (low : (C.label x).offset ξ < C.tables.grade (startingMask C.label ξ)) :
    ∃ ys : Fin 1 → M, Occurs s D (Fin.append (xs ∘ f) ys) := by
  obtain ⟨G,j⟩ := strip hc hd True
  have hl := j.left
  have hr := j.right
  have grade := (j.grade ξ).trans (max_eq_left full)
  let G₀ := G.project ξ (Order.le_succ ξ)
  have minimal : G₀.tables.MinimalOver (finalTop G₀.label) (Finset.univ.image (Fin.castAdd 1)) := by
    rw [G.top_after_projection]
    simpa only [G₀,Chart.project,carrier,Finset.map_eq_image,Fin.coe_castAddEmb] using hl.minimal_start_of_low grade present low
  obtain ⟨ys,named,labels⟩ := rec.2 _ C.base _ G₀ hl.fits minimal xs occ.1 (fun i => by
    rw [← proj,occ.2,hl.label]; rfl)
  let zs := Fin.append xs ys
  let dx := zs ∘ donorInclusion f 1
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
  change G.tables.grade B = C.tables.grade (startingMask C.label ξ) at grade
  have ix : Fin.castAdd 1 x ∈ B := mem_startingMask.mpr (hl.label x ▸ mem_startingMask.mp present)
  have lx : (G.label (Fin.castAdd 1 x)).offset ξ < G.tables.grade B := by simpa only [hl.label,grade,Fin.coe_castAddEmb] using low
  have atx : s (zs (Fin.castAdd 1 x)) = G.label (Fin.castAdd 1 x) := by simpa [zs] using (occ.2 x).trans (hl.label x)
  have actual := G.tables.low_forces_row thisBlock ix (atx ▸ lx)
  have expected := G.tables.low_forces_row (G.blocks ξ (Order.lt_succ ξ)) ix lx
  have eq := Chart.rigid_at_cap (D := D) (E := E) rfl
    (fun i => (projects _).trans (congrArg (Stamp.project ξ) (hr.label i).symm)) (V := carrier (Fin.castAddEmb 1))
    (by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      change s (dx (Fin.castAdd 1 j)) = _
      rw [tuple,Fin.append_left]; exact (occ.2 _).trans ((hc.label j).symm.trans (hd.label j)))
    hm full above (by
      intro i hi
      let z := donorInclusion f 1 i
      have iz : z ∈ B := mem_startingMask.mpr (hr.label i ▸ mem_startingMask.mp hi)
      have he := (actual z iz).trans (expected z iz).symm
      change min ((s (zs z)).offset ξ) _ = min ((D.label i).offset ξ) _
      rw [← grade,hr.label]
      exact he)
  exact ⟨ys,tuple ▸ nameD,fun i => tuple ▸ congrFun eq i⟩

end VCSimpler.Reading
