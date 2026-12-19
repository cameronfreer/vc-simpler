module

public import VCSimpler.ColoredSpan
public import VCSimpler.ColoredDegrees

/-! # Exact cost of the obstruction -/

@[expose] public section

namespace VCSimpler.ColorFork

open Chart

variable (n : ℕ) {ξ : Ordinal.{0}} (pos : 0 < ξ)

/-- The lower bound in `overflow` is attained at grade one. -/
theorem sharp :
    ∃ (k : ℕ) (G : Chart (Fin k) ξ) (c : Fin k → ℕ) (f g : Fin (n+2) ↪ Fin k),
      G.tables.ColorLaw c ∧ Copy (donor n pos) Fin.val G c f ∧
      Copy (donor n pos) (paint n) G c g ∧ f 0 = g 0 ∧
      G.topGrade = 1 ∧ (support G c).card = n+2 := by
  let d (i : Fin (n+2)) := if i.val = n+1 then 0 else i.val
  have eq (i j) : d i = d j ↔ paint n i = paint n j := by
    simp only [d,paint,Fin.ext_iff,Fin.val_zero]
    split_ifs <;> omega
  have agree (i : Fin 1) : (atZero n i).val = d (atZero n i) := by simp [d,atZero]
  have left := (root_copy n pos Fin.val).1
  obtain ⟨k,G,c,f,g,hf,hg,comm,law,_,l,r,cov,gr,_,_⟩ :=
    colored_span left left (Intervals.colors Fin.val) (Intervals.colors d) agree
  have lp : Copy (donor n pos) Fin.val G c f := ⟨hf,by simp [l]⟩
  have rp : Copy (donor n pos) (paint n) G c g := ⟨hg,fun i j => by rw [r,r]; exact eq i j⟩
  have shared : f 0 = g 0 := congrArg (fun t : Fin 1 ↪ Fin k => t 0) comm
  refine ⟨k,G,c,f,g,law,lp,rp,shared,?_,?_⟩
  · have q : (donor n pos).topGrade = 1 := grade_one n pos
    simpa only [atGrade_self,q,max_self] using gr ξ
  · apply le_antisymm _ (overflow n pos lp rp shared)
    have sub : support G c ⊆ Finset.range (n+2) := by
      intro b hb
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
      apply Finset.mem_range.mpr
      rcases cov x with ⟨i,rfl⟩ | ⟨j,rfl⟩
      · exact (l i).trans_lt i.isLt
      · rw [r]
        unfold d
        split <;> omega
    simpa using Finset.card_le_card sub

end VCSimpler.ColorFork
