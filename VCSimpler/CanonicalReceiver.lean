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
  refine ⟨law,receives_of_one law ?_⟩
  intro n A D dEmbed minimal _ xs occA
  let A₀ : Context ξ l := ⟨n,rec.1.namedChart A.base xs occA.1,xs,occA.1,fun _ => rfl⟩
  let h := D.tables.grade (startingMask D.label ξ)
  let bound := max h (max (limiting ξ l x).toNat
    (Finset.univ.sup (fun i => ((D.label i).offset ξ).toNat)))
  obtain ⟨B,sub⟩ := exists_cover rec.1 (Sum.elim xs (fun _ : Unit => x))
  obtain ⟨C,hb,large⟩ := B.higher rec.1 unbounded bound
  have ac : A₀ ≤ C := by rintro _ ⟨i,rfl⟩; exact hb (sub ⟨.inl i,rfl⟩)
  let f : Fin n ↪ Fin C.size := ⟨inclusion ac,(chart_fits rec.1 ac).1⟩
  obtain ⟨i,hi⟩ := hb (sub ⟨.inr (),rfl⟩)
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
    (fun j => (occA.2 j).symm.trans (congrArg s (point_inclusion ac j).symm))
  have occ : Occurs s U C.point := ⟨C.occurs.1,fun _ => rfl⟩
  rw [← show C.point ∘ f = xs from funext (point_inclusion ac)]
  apply receive_over_low rec law (canonical_project rec.1) acEmbed dEmbed _ occ (minimal trivial)
    _ _ ix low
  · rw [grade]; exact (le_max_left ..).trans large.le
  · intro j _ finite
    rw [grade,← ENat.natCast_toNat finite]
    have hj := Finset.le_sup (f := fun i => ((D.label i).offset ξ).toNat) (Finset.mem_univ j)
    exact ENat.natCast_lt_natCast.mpr ((hj.trans ((le_max_right ..).trans (le_max_right ..))).trans_lt large)

end VCSimpler.Reading
