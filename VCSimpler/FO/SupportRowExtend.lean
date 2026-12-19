module

public import VCSimpler.FO.SupportRowPropagate

/-! # Subideal caps and recorded rounds after adjoining an inactive cell
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportRow
open Finset UnsignedCode SupportGrade
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I P Q : Finset ι} {i j : ι} {A B C W : Finset X}
  {p : Data X} {r s u : ℕ → Finset X} {k t : ℕ}


variable {J : Type} {L : Records X J} {R : Family ι X}


theorem Valid.fits_old (v : Valid D L R P) (hp : D.Ideal P)
    (hq : D.Ideal Q) (qp : Q ⊆ P) (eq : D.grade P B = k)
    (left : restrictTo (D.carrier P) r = R P (B ∩ D.carrier P)) :
    Fits k (D.grade Q B) (B ∩ D.carrier Q)
      (restrictTo (D.carrier Q) r) (R Q (B ∩ D.carrier Q)) := by
  have f := v.smaller (B := B ∩ D.carrier P) inter_subset_right hq qp
  have hit := inter_small (B := B) (D.carrier_mono qp)
  rw [D.grade_trace hp,eq,D.grade_congr hq hit,hit] at f
  rw [restrict_of_eq left (D.carrier_mono qp)]
  exact f

/-- On a subideal containing the last cell, erase that cell on both
sides of the comparison. It is still maximal and still inactive there. -/
theorem extend_fits (h : D.Coherent) (hp : D.Ideal P) (out : j ∉ P)
    (pre : D.pred j ⊆ P) (e : D.d B j = D.a B j)
    (v : Valid D L R P) (pr : Prior D L R (insert j P))
    (left : restrictTo (D.carrier P) r = R P (B ∩ D.carrier P))
    (fr : Follows D L B j (D.grade (insert j P) B) r)
    (hq : D.Ideal Q) (lt : Q ⊂ insert j P) :
    Fits (D.grade (insert j P) B) (D.grade Q B) (B ∩ D.carrier Q)
      (restrictTo (D.carrier Q) r) (R Q (B ∩ D.carrier Q)) := by
  have eq := (D.grade_insert_inactive hp pre e).symm
  by_cases hj : j ∈ Q
  case neg =>
    exact v.fits_old hp hq (fun i iq => (mem_insert.mp (lt.1 iq)).resolve_left
      (by rintro rfl; exact hj iq)) eq left
  have max : MaximalIn D (insert j P) j := ⟨mem_insert_self _ _,by rwa [erase_insert out]⟩
  have mx := max.sub hq lt.1 hj
  have qp : Q.erase j ⊆ P := by
    intro i iq
    obtain ⟨ne,iq⟩ := mem_erase.mp iq
    exact (mem_insert.mp (lt.1 iq)).resolve_left ne
  have old := v.fits_old hp mx.2 qp eq left
  have tie := (D.grade_insert_inactive mx.2 (erase_pre hq hj) e).symm
  rw [insert_erase hj] at tie
  rw [tie] at old
  have le := h.d_le_grade hq hj B
  have upper := D.grade_mono hq (D.ideal_insert hp pre) lt.1 B
  rcases old with same | ⟨lo,same⟩
  · have vq := pr Q hq lt
    have gq := vq (B ∩ D.carrier Q) inter_subset_right
    have pol := gq.policy j mx (trace_inactive hj e)
    rw [D.grade_trace hq] at pol
    have fs := pol.of_trace hj
    have hit := inter_small (B := B) (D.carrier_mono (erase_subset j Q))
    have tr := vq.agree (pr.sub lt.1) (B := B ∩ D.carrier Q) inter_subset_right
      mx.2 (erase_subset j Q) (by rw [D.grade_trace hq,D.grade_congr mx.2 hit,tie])
    rw [hit] at tr
    rw [← tr] at same
    have both := propagate hj hq le upper fr fs same
    rw [restrict_self (fun t => (gq.sub t).trans inter_subset_right)] at both
    exact .inl both
  · exact .inr ⟨lo,propagate hj hq le upper fr (follows_stay h L e le) same⟩

/-- Rigidity detects the prescribed departure already on the old ideal.
Priority then propagates the recorded prefix onto the new cell. -/
theorem extend_record (h : D.Coherent) (l : L.OnCells D)
    (hp : D.Ideal P) (pre : D.pred j ⊆ P) (e : D.d B j = D.a B j)
    (v : Valid D L R P) (b : B ⊆ D.carrier (insert j P)) (sub : ∀ t, r t ⊆ B)
    (left : restrictTo (D.carrier P) r = R P (B ∩ D.carrier P))
    (fr : Follows D L B j (D.grade (insert j P) B) r)
    {z : J} (early : Early D L (insert j P) B z) :
    Same (D.grade (insert j P) B) r (restrictTo (D.carrier (insert j P)) (L.cut z)) := by
  obtain ⟨mask,loss⟩ := early
  have hi := D.ideal_insert hp pre
  have pi := subset_insert j P
  have jp := mem_insert_self j P
  have hit {A} (sm : A ⊆ D.carrier (insert j P)) : L.mask z ∩ A = B ∩ A := by
    rw [← mask,inter_small sm]
  have eq := (D.grade_insert_inactive hp pre e).symm
  have red := Records.reduces l h hi z
    (k := D.grade (insert j P) B) (by rw [← mask,D.grade_trace hi])
  rw [mask] at red
  have old := (v _ inter_subset_right).record z (hit (D.carrier_mono pi))
  rw [D.grade_trace hp,eq] at old
  have lost : L.cut z (D.grade (insert j P) B) ∩ D.carrier P ≠ B ∩ D.carrier P := by
    intro fix
    have whole := h.rigid_ideal hi hp pi red eq
      (by rw [inter_small (D.carrier_mono pi),fix])
    rw [inter_right_idem,inter_eq_left.mpr b] at whole
    exact loss whole
  have le := h.d_le_grade hi jp B
  have fz := follows_record h l e le (hit (D.cell_sub jp))
  have both := propagate jp hi le le_rfl fr fz (by
    have old' := old lost
    have op : D.carrier ((insert j P).erase j) ⊆ D.carrier P :=
      D.carrier_mono (fun i iq => (mem_insert.mp (mem_erase.mp iq).2).resolve_left (mem_erase.mp iq).1)
    have tr := old'.restrict (D.carrier ((insert j P).erase j))
    rwa [← left,restrict_twice op,restrict_twice op] at tr)
  rwa [restrict_self (fun t => (sub t).trans b)] at both

end
end VCSimpler.FO.Unsigned.SupportRow
