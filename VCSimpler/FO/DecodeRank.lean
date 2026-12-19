module

public import VCSimpler.FO.GraphElementaryRank
import VCSimpler.FO.UnusedAgreement

/-! # Back-and-forth on the decoded centers

At graph depth ω the centers agree on all auxiliary formulas. Each
additional graph move can therefore match a center with a center.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti CutLift

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {n : ℕ} {a : Fin n → Center G} {b : Fin n → Center H} {δ : Ordinal.{0}}

/-- At depth ω every auxiliary formula agrees on the two tuples of centers.
This applies again after each extension that retains depth at least ω. -/
theorem decode_realize_iff_of_graph_bf
    (h : @BFEquiv lang _ V W (model G) (model H) (ω : Ordinal.{0}) n
      (Subtype.val ∘ a) (Subtype.val ∘ b)) (φ : Auxiliary.lang.Formula (Fin n)) :
    letI := T2.decode Auxiliary.lang G
    letI := T2.decode Auxiliary.lang H
    φ.Realize a ↔ φ.Realize b := by
  let := model G
  let := model H
  let := T2.decode Auxiliary.lang G
  let := T2.decode Auxiliary.lang H
  have same := graph_bf_omega_iff.mp h
  exact (Auxiliary.PrimeModel.readOwners G id φ (Subtype.val ∘ a)
    (fun i => (a i).property)).symm.trans ((same _).trans
      (Auxiliary.PrimeModel.readOwners H id φ (Subtype.val ∘ b) (fun i => (b i).property)))

/-- A center move can be answered by a center while retaining the graph
depth ω + δ, hence also the complete auxiliary type of the extended tuple. -/
theorem exists_center_of_graph_bf
    (h : @BFEquiv lang _ V W (model G) (model H) (ω + (δ + 1)) n
      (Subtype.val ∘ a) (Subtype.val ∘ b)) (x : Center G) :
    ∃ y : Center H, @BFEquiv lang _ V W (model G) (model H) (ω + δ) (n + 1)
      (Subtype.val ∘ Fin.snoc a x) (Subtype.val ∘ Fin.snoc b y) := by
  let := model G
  let := model H
  rw [← add_assoc, BFEquiv.add_one] at h
  obtain ⟨y, hy⟩ := h.2.1 x.val
  have same := graph_bf_omega_iff.mp (hy.mono le_self_add)
  have own := same (T2.center (Fin.last n))
  rw [T2.realize_center, T2.realize_center, Fin.snoc_last, Fin.snoc_last] at own
  exact ⟨⟨y, own.mp x.property⟩, by simpa only [Fin.comp_snoc] using hy⟩

/-- Decoding costs an initial ω of graph depth, for arbitrary graphs. -/
theorem decode_bf_of_graph_bf
    (h : @BFEquiv lang _ V W (model G) (model H) (ω + δ) n
      (Subtype.val ∘ a) (Subtype.val ∘ b)) :
    @BFEquiv Auxiliary.lang _ (Center G) (Center H)
      (T2.decode Auxiliary.lang G) (T2.decode Auxiliary.lang H) δ n a b := by
  let := model G
  let := model H
  let := T2.decode Auxiliary.lang G
  let := T2.decode Auxiliary.lang H
  induction δ using Ordinal.limitRecOn generalizing n with
  | zero =>
    rw [add_zero] at h
    rw [BFEquiv.zero, sameAtomicType_iff]
    refine ⟨fun i j => Subtype.ext_iff.trans
      ((h.sameAtomicType.eq_iff i j).trans Subtype.ext_iff.symm), ?_⟩
    intro k r f
    exact (Auxiliary.realize_formulaRel r f a).symm.trans
      ((decode_realize_iff_of_graph_bf h _).trans (Auxiliary.realize_formulaRel r f b))
  | add_one δ ih =>
    rw [BFEquiv.add_one]
    refine ⟨ih (h.mono (add_le_add le_rfl le_self_add)), ?_, ?_⟩
    · intro x
      obtain ⟨y, hy⟩ := exists_center_of_graph_bf h x
      exact ⟨y, ih hy⟩
    · intro y
      obtain ⟨x, hx⟩ := exists_center_of_graph_bf h.symm y
      exact ⟨x, ih hx.symm⟩
  | limit δ lim ih =>
    rw [BFEquiv.limit lim]
    exact fun β lt => ih β lt (h.mono (add_le_add le_rfl lt.le))

/-- In particular, the empty tuples in the decoded structures agree at δ. -/
theorem decode_bf_empty_of_graph_bf
    (h : @BFEquiv lang _ V W (model G) (model H) (ω + δ) 0 Fin.elim0 Fin.elim0) :
    @BFEquiv Auxiliary.lang _ (Center G) (Center H)
      (T2.decode Auxiliary.lang G) (T2.decode Auxiliary.lang H) δ 0 Fin.elim0 Fin.elim0 := by
  apply decode_bf_of_graph_bf
  rwa [Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → Center G)) Fin.elim0,
    Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → Center H)) Fin.elim0]

end VCSimpler.FO.TriangleGraph.Wide
