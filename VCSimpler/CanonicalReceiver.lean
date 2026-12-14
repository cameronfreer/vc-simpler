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
  obtain ⟨B,sub⟩ := exists_cover rec.1 (Sum.elim xs (fun _ : Unit => x))
  obtain ⟨C,hb,large⟩ := B.higher rec.1 unbounded
    (max (D.atGrade ξ) (max (limiting ξ l x).toNat
      (Finset.univ.sup (fun i => ((D.label i).offset ξ).toNat))))
  obtain ⟨full,low,above⟩ := (max_lt_iff.mp large).imp_right max_lt_iff.mp
  have ac : A₀ ≤ C := by rintro _ ⟨i,rfl⟩; exact hb (sub ⟨.inl i,rfl⟩)
  let f : Fin n ↪ Fin C.size := ⟨inclusion ac,(chart_fits rec.1 ac).1⟩
  obtain ⟨i,hi⟩ := hb (sub ⟨.inr (),rfl⟩)
  change C.point i = x at hi
  let U := C.chart.appendBlock (C.limiting_lawful rec.1)
  have start : startingMask U.label ξ = finalTop C.chart.label := by
    ext j; simp only [mem_startingMask,mem_finalTop,← Stamp.project_eq_none,U,appendBlock,append_project]
  have occ : Occurs s U C.point := ⟨C.occurs.1,fun j => by
    simp only [U,appendBlock,appendLabel,s,canonical,C.occurs.2,Function.comp_apply]⟩
  have acEmbed : A.Embeds U f := (chart_fits rec.1 ac).embeds_of_labels (A := A) (D := U)
    (fun j => (occA.2 j).symm.trans ((congrArg s (point_inclusion ac j).symm).trans (occ.2 _)))
  have ix := mem_finalTop.mpr ((C.occurs.2 i).symm.trans ((congrArg l hi).trans ht))
  rw [← show C.point ∘ f = xs from funext (point_inclusion ac)]
  refine receive_over_low rec law (canonical_project rec.1) acEmbed dEmbed _ occ (minimal trivial)
    ?_ ?_ (start ▸ ix) ?_
  · rw [start]; exact full.le
  · intro j _ finite
    rw [start,← ENat.natCast_toNat finite]
    exact ENat.natCast_lt_natCast.mpr ((Finset.le_sup
      (f := fun i => ((D.label i).offset ξ).toNat) (Finset.mem_univ j)).trans_lt above)
  · rw [start]
    change (C.chart.appendLabel (limiting ξ l ∘ C.point) i).offset ξ < _
    rw [C.chart.append_offset (C.limiting_lawful rec.1) ix,Function.comp_apply,hi,
      ← ENat.natCast_toNat resolves]
    exact ENat.natCast_lt_natCast.mpr low

end VCSimpler.Reading
