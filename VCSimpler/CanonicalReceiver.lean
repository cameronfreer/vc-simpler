module

public import VCSimpler.ResolvedReception

/-! # The canonical successor receives at unbounded grade as soon as a point resolves -/

@[expose] public section

namespace VCSimpler.Reading

open Coding Chart Context

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

theorem canonical_project (law : Lawful ξ l) (x : M) : (canonical ξ l x).project ξ = l x := by
  rcases he : l x with _ | w
  · simp [canonical,he,Stamp.project_depart]
  · simpa only [canonical,he,Option.some_or] using law.visible x

theorem canonical_receives (rec : Receiver ξ l) (unbounded : gradeBound ξ l = ⊤)
    {x : M} (ht : l x = none) (resolves : limiting ξ l x ≠ ⊤) :
    Receiver (Order.succ ξ) (canonical ξ l) := by
  classical
  let s := canonical ξ l
  have law : Lawful (Order.succ ξ) s := canonical_lawful rec.1
  refine ⟨law,?_⟩
  intro n a k D fit minimal xs named root
  let A := law.namedChart a xs named
  let A₀ : Context ξ l := ⟨n,rec.1.namedChart a xs named,xs,named,fun _ => rfl⟩
  let h := D.tables.grade (startingMask D.label ξ)
  let bound := max h (max (limiting ξ l x).toNat
    (Finset.univ.sup (fun i => ((D.label i).offset ξ).toNat)))
  obtain ⟨R,rx⟩ := exists_cover rec.1 (fun _ : Unit => x)
  have di := directed rec.1
  obtain ⟨B,hr,ha⟩ := exists_ge_ge R A₀
  obtain ⟨Z,hz⟩ := iSup_eq_top.mp unbounded (bound : ℕ∞) (ENat.natCast_lt_top _)
  obtain ⟨C,hb,hz'⟩ := exists_ge_ge B Z
  have large : bound < C.topGrade := (ENat.natCast_lt_natCast.mp hz).trans_le (grade_mono rec.1 hz')
  have ac := ha.trans hb
  let f : Fin n ↪ Fin C.size := ⟨inclusion ac,(chart_fits rec.1 ac).1⟩
  obtain ⟨i,hi⟩ := hr.trans hb (rx ⟨(),rfl⟩)
  change C.point i = x at hi
  let U := law.namedChart C.chart.base C.point C.occurs.1
  have pr (j) : (U.label j).project ξ = C.chart.label j := (canonical_project rec.1 _).trans (C.occurs.2 j)
  have start : startingMask U.label ξ = finalTop C.chart.label := by
    ext j; simp only [mem_startingMask,mem_finalTop,← Stamp.project_eq_none,pr]
  have grade : U.tables.grade (startingMask U.label ξ) = C.topGrade := congrArg _ start
  have ix : i ∈ startingMask U.label ξ := mem_startingMask.mpr (Stamp.project_eq_none.mp
    ((pr i).trans ((C.occurs.2 i).symm.trans (hi ▸ ht))))
  have iu : 0 < limiting ξ l x := by
    rw [← hi]; exact (C.limiting_lawful rec.1).pos (start ▸ ix)
  have off : (U.label i).offset ξ = limiting ξ l x := by
    change (canonical ξ l (C.point i)).offset ξ = _
    simp [canonical,hi,ht,Stamp.offset_depart ξ iu]
  have low : (U.label i).offset ξ < U.tables.grade (startingMask U.label ξ) := by
    rw [off,grade,← ENat.natCast_toNat resolves]
    exact_mod_cast (le_max_left .. |>.trans (le_max_right ..) : (limiting ξ l x).toNat ≤ bound).trans_lt large
  have acEmbed : A.Embeds U f := (chart_fits rec.1 ac).embeds_of_labels (A := A) (D := U)
    (fun j => congrArg s (point_inclusion ac j).symm)
  have dEmbed : A.Embeds D (Fin.castAddEmb k) := fit.embeds_of_labels root
  have hm : D.tables.MinimalOver (finalTop D.label) (carrier (Fin.castAddEmb k)) := by
    simpa only [carrier,Finset.map_eq_image,Fin.coe_castAddEmb] using minimal
  have above : ∀ j ∈ startingMask D.label ξ, (D.label j).offset ξ ≠ ⊤ →
      (D.label j).offset ξ < U.tables.grade (startingMask U.label ξ) := by
    intro j _ finite
    rw [grade,← ENat.natCast_toNat finite]
    exact_mod_cast (Finset.le_sup (f := fun i => ((D.label i).offset ξ).toNat) (Finset.mem_univ j)
      |>.trans (le_max_right ..) |>.trans (le_max_right ..) : ((D.label j).offset ξ).toNat ≤ bound).trans_lt large
  have full : h ≤ U.tables.grade (startingMask U.label ξ) := grade ▸ (le_max_left .. |>.trans large.le)
  have occ : Occurs s U C.point := ⟨C.occurs.1,fun _ => rfl⟩
  have ans := receive_over_low rec law (canonical_project rec.1) acEmbed dEmbed C.point occ hm full above ix low
  have eq : C.point ∘ f = xs := funext (point_inclusion ac)
  exact eq ▸ ans

end VCSimpler.Reading
