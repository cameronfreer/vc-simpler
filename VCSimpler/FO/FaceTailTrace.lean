module

public import VCSimpler.FO.FaceFamilyLabels
public import VCSimpler.FO.OrderMarkers

/-! # Finding a face on which an early tail round sees the terminal trace -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceFamily.Labels

open Finset OrderMarkers VCSimpler.FO.Unsigned.System System.LinearLabels

variable {J X : Type} [LinearOrder J]

private theorem earlier_tail (tail : (wfPart J)ᶜ.Nonempty) (s : Finset (J × ℕ)) :
    ∃ i : J, i ∉ wfPart J ∧ ∀ z ∈ s, z.1 ∉ wfPart J → i < z.1 := by
  classical
  obtain ⟨j,hj⟩ := tail
  let T := (insert j (s.image Prod.fst)).filter (· ∉ wfPart J)
  have ne : T.Nonempty := ⟨j,mem_filter.mpr ⟨mem_insert_self _ _,hj⟩⟩
  obtain ⟨i,hi,lt⟩ := exists_lower_tail (mem_filter.mp (T.min'_mem ne)).2
  refine ⟨i,hi,fun z hz h => lt.trans_le (T.min'_le _ ?_)⟩
  exact mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem Prod.fst hz),h⟩

variable {F : FaceFamily (J × ℕ) X} (L : F.Labels J)

/-- Add many generators of one round strictly below the tail rounds of the
home face. A nonempty tail is needed since unmarked points also survive.
For the order sum with the reverse naturals this holds automatically. -/
theorem tail_trace
    (bounded : ∀ s a i t, L.mark s a = some (i,t) → ∃ z ∈ s, z.1 = i)
    {x : X} (hx : x ∈ terminal L.marks) (m : ℕ)
    (tail : (wfPart J)ᶜ.Nonempty) :
    ∃ (i : J) (s Q : Finset (J × ℕ)), i ∉ wfPart J ∧ (∀ z ∈ Q, z.1 = i) ∧
      1 < s.card ∧ Q ⊆ s ∧ m+1 < Q.card ∧ x ∈ univ.map (F.pos s) ∧
      time i (L.marks x) = ⊤ ∧
      trace (start L.marks i) (univ.map (F.pos s)) =
        trace (terminal L.marks) (univ.map (F.pos s)) := by
  obtain ⟨i,hi,low⟩ := earlier_tail tail (F.support x)
  let Q := (range (m+2)).map (copiesAt i)
  let s := F.support x ∪ Q
  have same : ∀ z ∈ Q, z.1 = i := by
    intro z hz
    obtain ⟨n,_,rfl⟩ := mem_map.mp hz
    rfl
  have sub : Q ⊆ s := subset_union_right
  have size : Q.card = m+2 := by simp [Q]
  have big : 1 < s.card := (show 1 < Q.card by omega).trans_le (card_le_card sub)
  refine ⟨i,s,Q,hi,same,big,sub,by omega,(F.mem s x).mpr subset_union_left,?_,?_⟩
  · change survives (L.marks x) at hx
    cases h : L.marks x with
    | none => rfl
    | some p =>
      obtain ⟨j,t⟩ := p
      rw [h] at hx
      obtain ⟨z,hz,rfl⟩ := bounded (F.support x) (home F x).choose j t h
      exact ite_eq_right (low z hz hx).ne'
  · ext y
    rw [mem_trace,mem_trace]
    refine and_congr_right fun hy => ?_
    obtain ⟨a,_,rfl⟩ := mem_map.mp hy
    change present i (L.marks (F.pos s a)) ↔ survives (L.marks (F.pos s a))
    rw [L.read]
    cases h : L.mark s a with
    | none => exact Iff.rfl
    | some p =>
      obtain ⟨j,t⟩ := p
      obtain ⟨z,hz,rfl⟩ := bounded s a j t h
      change i ≤ z.1 ↔ z.1 ∉ wfPart J
      constructor
      · intro le hj
        exact hi (le.eq_or_lt.elim (fun e => e.symm ▸ hj) (wfPart_initial hj))
      · intro hj
        rcases mem_union.mp hz with old | added
        · exact (low z old hj).le
        · exact (same z added).symm.le

end VCSimpler.FO.Unsigned.FaceFamily.Labels
