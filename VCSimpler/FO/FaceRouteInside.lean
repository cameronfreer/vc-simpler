module

public import VCSimpler.FO.FaceRouteData
import VCSimpler.FO.FaceSeedMaps

/-! # Recovering run edges inside the seed

A listing of an edge contained in the embedded seed lifts pointwise to
the seed. Reflection of the diagonal row then recovers a visible point
of the prescribed path.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.Survival FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section

variable {G X M : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)]
  [lang.Structure M] [DecidableEq M]
  (f : Base G ↪[lang] M) (h : L.Placed) (l : Laws M)

omit [DecidableEq X] [DecidableEq M] in
theorem carried_inj {n : ℕ} [NeZero n] {x y : X} (hx : L.Visible n x) (hy : L.Visible n y)
    (eq : carried f L n x = carried f L n y) : x = y :=
  L.injective hx hy (map_injective (atVertex f n) eq)

open UnsignedCode in
omit [DecidableEq G] [DecidableEq M] in
private theorem inside_edgeAt {n : ℕ} [NeZero n] (b : Fin (width n) → Base G) (t : Base G) :
    MapClause.EdgeAt n (f ∘ b) (f t) ↔ MapClause.EdgeAt n b t := by
  have eq : ForRule.pack .factorial (fun _ : Fin n => f ∘ b) (f t) (f t) =
      f ∘ ForRule.pack .factorial (fun _ : Fin n => b) t t := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [ForRule.pack,Function.uncurry]
    | right i => simp [ForRule.pack]
  rw [MapClause.EdgeAt,MapClause.EdgeAt,Row,Row,eq,f.map_rel]

include h l in
/-- At any index where all vertices lie in the seed, the run edge is
the image of the support of a visible point at level `i+1`. -/
theorem old_edge (r : Auxiliary.Survival.Run (route f)) (i : ℕ)
    (sub : (r.edge i : Set M) ⊆ Set.range f) :
    ∃ x, L.Visible (i+1) x ∧ r.edge i = carried f L (i+1) x := by
  obtain ⟨a,ha,ea⟩ := (r.follows.tail (Nat.zero_le i)).listed l
  have old (j) : ∃ b, f b = a j := by
    apply sub
    rw [← ea]
    exact mem_image_of_mem a (mem_univ j)
  choose b hb using old
  have eq : f ∘ b = a := funext hb
  have edge := ha.1
  rw [← eq,← sent_value f h l,inside_edgeAt] at edge
  obtain ⟨v,hv,x,hx,ev⟩ := (h.edge _ _).mp edge
  refine ⟨x,hx,?_⟩
  rw [← ea,← eq,hv,carried,← ev,map_eq_image,image_image]
  rfl

end
end VCSimpler.FO.FacePool.Levels
