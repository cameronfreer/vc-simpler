module

public import VCSimpler.Overlap

/-! # Restriction and lifting in the ambient point set -/

@[expose] public section

namespace VCSimpler.Piece

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {X : Type} [DecidableEq X] {C : Piece X}

def ambient (C : Piece X) (s : Finset C.points) : Finset X :=
  s.map (Function.Embedding.subtype _)

@[simp] theorem mem_ambient {s : Finset C.points} (x : C.points) :
    x.val ∈ C.ambient s ↔ x ∈ s := Finset.mem_map' _

theorem ambient_subset (s : Finset C.points) : C.ambient s ⊆ C.points :=
  fun _ hx => Finset.property_of_mem_map_subtype _ hx

@[simp] theorem cut_ambient (s : Finset C.points) : C.cut (C.ambient s) = s := by
  ext x; simp

@[simp] theorem ambient_cut (B : Finset X) : C.ambient (C.cut B) = B ∩ C.points := by
  ext x
  by_cases hx : x ∈ C.points
  · simp only [mem_ambient (⟨x,hx⟩ : C.points), mem_cut, Finset.mem_inter, hx, and_true]
  · exact ⟨fun h => (hx (ambient_subset _ h)).elim, fun h => (hx (Finset.mem_inter.mp h).2).elim⟩

theorem minimal_iff_ambient (C : Piece X) {B V : Finset X} (hv : V ⊆ C.points) :
    C.minimal B V ↔ ∀ W, C.thin W B → W ∩ V = B ∩ V → W ∩ C.points = B ∩ C.points := by
  constructor
  · intro hm W hw he
    exact C.cut_eq_iff.mp (hm _ hw (by simpa only [← C.cut_inter] using congrArg C.cut he))
  · intro hm w hw he
    have eq := congrArg C.ambient he
    change C.ambient (w ∩ C.cut V) = C.ambient (C.cut B ∩ C.cut V) at eq
    rw [← C.cut_inter, ambient, Finset.map_inter] at eq
    change C.ambient w ∩ C.ambient (C.cut V) = C.ambient (C.cut (B ∩ V)) at eq
    rw [ambient_cut, ambient_cut, Finset.inter_eq_left.mpr hv,
      Finset.inter_eq_left.mpr (Finset.inter_subset_right.trans hv)] at eq
    have equal := hm (C.ambient w) (by simpa only [thin,cut_ambient] using hw) eq
    simpa only [cut_ambient] using C.cut_eq_iff.mpr equal

theorem trace_thin (C : Piece X) {W B V} (h : C.thin W B) (hv : C.closed V) :
    C.thin (W ∩ V) (B ∩ V) := by
  simpa only [thin, cut_inter] using C.legal.trace hv.2 h

theorem lift_minimal (C : Piece X) {R B V} (hv : C.closed V) (h : C.thin R (B ∩ V)) :
    ∃ W, C.thin W B ∧ W ∩ V = R ∩ C.points ∧ C.minimal W V := by
  obtain ⟨w,hw,he,hm⟩ := Tables.exists_minimal_trace (C.legal.lift hv.2
    (show C.tables.Thin (C.cut R) (C.cut B ∩ C.cut V) by simpa only [thin, cut_inter] using h))
  refine ⟨C.ambient w, by simpa only [thin,cut_ambient] using hw, ?_, by simpa only [minimal,cut_ambient] using hm⟩
  have eq := congrArg C.ambient he
  have distributes (s t : Finset C.points) : C.ambient (s ∩ t) = C.ambient s ∩ C.ambient t := Finset.map_inter ..
  simpa only [distributes, ambient_cut,Finset.inter_eq_left.mpr hv.1] using eq

end VCSimpler.Piece
