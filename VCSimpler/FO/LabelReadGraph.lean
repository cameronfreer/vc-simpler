module

public import VCSimpler.FO.LabelReadMatch
public import VCSimpler.FO.EncodeBound

/-! # One graph move recovers the generated diagram

The decoded language has infinitely many relations. Play the actual node
first, then use complete first-order agreement in the graph to interpret
each auxiliary formula separately.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder HubFormulas Ordinal TauCeti CutLift Auxiliary.LabelRead

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {n : ℕ} {a : Fin n → Center G} {b : Fin n → Center H}
  {p : ℕ → Center G} {q : ℕ → Center H}

/-- The response at remaining depth ω can only be the corresponding path
node. We retain the full graph agreement for the tuple including that node. -/
theorem graph_bf_path_snoc (i : ℕ)
    (h : @BFEquiv lang _ V W (model G) (model H) (ω + 1 : Ordinal.{0}) n
      (Subtype.val ∘ a) (Subtype.val ∘ b)) :
    letI := T2.decode Auxiliary.lang G
    letI := T2.decode Auxiliary.lang H
    ∀ (_A : Auxiliary.Laws (Center G)) (B : Auxiliary.Laws (Center H)),
      B.order.Cofinal → Auxiliary.MarkedPath p → Auxiliary.MarkedPath q →
      @BFEquiv lang _ V W (model G) (model H) (ω : Ordinal.{0}) (n+1)
        (Subtype.val ∘ Fin.snoc a (p i)) (Subtype.val ∘ Fin.snoc b (q i)) := by
  let := T2.decode Auxiliary.lang G
  let := T2.decode Auxiliary.lang H
  intro A B co hp hq
  obtain ⟨z,hz⟩ := exists_center_of_graph_bf (δ := 0) (by simpa using h) (p i)
  rw [add_zero] at hz
  have t : SameType (Fin.snoc a (p i)) (Fin.snoc b z) :=
    fun φ => decode_realize_iff_of_graph_bf hz φ
  have e := t.path_reply A B co hp hq (Fin.last n) i (Fin.snoc_last ..)
  rw [Fin.snoc_last] at e
  rwa [← e]

/-- Base case of Reading the labels on center tuples. No countability
or stability bound is needed for this finite diagram conclusion. -/
theorem graph_bf_generated_match
    (h : @BFEquiv lang _ V W (model G) (model H) (ω + 1 : Ordinal.{0}) n
      (Subtype.val ∘ a) (Subtype.val ∘ b)) :
    letI := T2.decode Auxiliary.lang G
    letI := T2.decode Auxiliary.lang H
    ∀ (_A : Auxiliary.Laws (Center G)) (B : Auxiliary.Laws (Center H)),
      B.order.Cofinal → Auxiliary.MarkedPath p → Auxiliary.MarkedPath q →
      ∀ i : ℕ, Nonempty (Auxiliary.LabelRead.Match p q i a b) := by
  let := T2.decode Auxiliary.lang G
  let := T2.decode Auxiliary.lang H
  intro A B co hp hq i
  have pair := graph_bf_path_snoc i h A B co hp hq
  exact SameType.generated_match A B (fun φ => decode_realize_iff_of_graph_bf pair φ)

end VCSimpler.FO.TriangleGraph.Wide
