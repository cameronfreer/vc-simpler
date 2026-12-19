module

public import VCSimpler.FO.FaceTailEntry
public import VCSimpler.FO.FaceTailTrace
public import VCSimpler.FO.FaceTailGrade
public import VCSimpler.FO.EqualTerminalMatch

/-! # A nonempty terminal system from rounds beyond the well-founded part -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceFamily.Labels

open Finset OrderMarkers VCSimpler.FO.Unsigned.System System.LinearLabels
open scoped Classical ENat

variable {J X : Type} [LinearOrder J] [DecidableEq X]
  {F : FaceFamily (J × ℕ) X} (L : F.Labels J) {gen : (J × ℕ) ↪ X}
  (p : F.Presented gen) (stamp : L.Stamped gen)
  (bounded : ∀ s a i t, L.mark s a = some (i,t) → ∃ z ∈ s, z.1 = i)
  (tail : (wfPart J)ᶜ.Nonempty)

include p stamp bounded tail

/-- Place many time-one generators earlier in the tail than the support
of x. On this face x must attain the full grade, which is arbitrarily large. -/
theorem entry_top (x : X) (hx : x ∈ terminal L.marks) :
    F.atlas.system.b (terminal L.marks) x = ⊤ := by
  by_contra fin
  obtain ⟨m,eq⟩ := ENat.ne_top_iff_exists.mp fin
  obtain ⟨i,s,Q,hi,same,large,sub,sz,hC,late,tr⟩ := L.tail_trace bounded hx m tail
  have keep (z) (hz : z ∈ Q) : gen z ∈ terminal L.marks := by
    change survives (L.marks (gen z))
    rw [stamp.global_mark, survives, same z hz]
    exact hi
  have g := FaceFamily.grade_ge p large sub keep
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
  have hy : gen z ∈ univ.map (F.pos s) := by
    obtain ⟨a,ea,_⟩ := stamp z
    have one : gen z ∈ univ.map (F.pos {z}) := mem_map.mpr ⟨a,mem_univ _,ea⟩
    exact (F.mem _ _).mpr (((F.mem _ _).mp one).trans (singleton_subset_iff.mpr (sub hz)))
  have early : time i (L.marks (gen z)) = 1 := by
    simp [stamp.global_mark,same z hz,time]
  have le := entry_large (F.atlas.lawful_of_faces L.marks (F.legal L.labelled) i)
    (F.atlas.closed (F.chart s)) tr (mem_trace.mpr ⟨hC,hx⟩) (mem_trace.mpr ⟨hy,keep z hz⟩)
    early late (lt_of_le_of_lt (by omega : 1 ≤ m+1) (sz.trans_le g))
  rw [← eq] at le
  exact ((Nat.lt_succ_self m).trans (sz.trans_le g)).not_ge (ENat.natCast_le_natCast.mp le)

/-- All well-founded rounds are recovered. At their end the tail gives
survivors, and none of them has a bounded entry. -/
theorem height_tail :
    let S := F.atlas.system
    S.IsHeight (w J) ∧ S.remaining (w J) ≠ ∅ ∧ S.K (S.remaining (w J)) = ⊤ ∧
      ¬ System.Terminal.LowAt S (w J) := by
  have sch := (stamp.seeded p).schedule (F.legal L.labelled)
  have rem := (sch.remaining_eq le_rfl).trans (live_end L.marks)
  let i := tail.choose
  have hi := tail.choose_spec
  have hx : gen (i,0) ∈ terminal L.marks := by
    change survives (L.marks (gen (i,0)))
    rw [stamp.global_mark]
    exact hi
  refine ⟨sch.isHeight ?_,?_,?_,?_⟩
  · rw [live_end]
    rintro ⟨_,x,hx,fin⟩
    exact fin (L.entry_top p stamp bounded tail x hx)
  · rw [rem]
    exact Set.ne_empty_iff_nonempty.mpr ⟨_,hx⟩
  · rw [rem]
    apply top_unique
    rw [← L.entry_top p stamp bounded tail _ hx]
    exact iSup_mono (fun j => (F.atlas.system.round (terminal L.marks)).bound j (gen (i,0)))
  · rw [System.Terminal.LowAt,rem]
    rintro ⟨x,hx,lt⟩
    rw [L.entry_top p stamp bounded tail x hx] at lt
    exact lt.not_ge le_top

end VCSimpler.FO.Unsigned.FaceFamily.Labels
