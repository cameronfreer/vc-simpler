module

public import VCSimpler.FO.AuxiliaryTheory
public import VCSimpler.FO.AuxiliaryMapWeights

/-! # Recovering a light family from its vertex union

The table clauses are bounded in the number of vertices. Any excess
of edges is already visible on the union of n+1 edges. Hence the test
on the actual support of a light family always applies.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language Finset

variable {M : Type} [lang.Structure M] [DecidableEq M] {n : ℕ} [NeZero n]
  (h : LocalLaws M)

open scoped Classical in
/-- The edges whose support lies in U, counted without order or repetition. -/
noncomputable def edgesOn (n : ℕ) [NeZero n] (U : Finset M) :=
  U.powerset.filter fun A => ∃ a, MapClause.EdgeAt n a (h.order.value 1) ∧ univ.image a = A

theorem mem_edgesOn {U A : Finset M} :
    A ∈ edgesOn h n U ↔ A ⊆ U ∧
    ∃ a, MapClause.EdgeAt n a (h.order.value 1) ∧ univ.image a = A := by
  simp only [edgesOn, mem_filter, mem_powerset]

theorem edge_width {U A : Finset M} (ha : A ∈ edgesOn h n U) : A.card = width n := by
  obtain ⟨_,a,edge,rfl⟩ := (mem_edgesOn h).mp ha
  have inj := (h.listed_edges (a := fun _ : Fin n => a) edge 0).1
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]

noncomputable def index (U : Finset M) : Fin U.card → M :=
  Subtype.val ∘ U.equivFin.symm

noncomputable def thresholds (n : ℕ) (i : Fin (n+1)) := h.order.value i.val

omit [DecidableEq M] in
theorem light_table (U : Finset M) (vert : ∀ x ∈ U, Vertex (n-1) x)
    (light : LightSet (n-1) (U : Set M)) (size : U.card ≤ (n+1)*width n) :
    Permitted admitted (readTable (index U) (thresholds h n)) := by
  have vr : ∀ i, Vertex (n-1) (index U i) := fun i => vert _ (U.equivFin.symm i).property
  have inj : Function.Injective (index U) := Subtype.val_injective.comp U.equivFin.symm.injective
  refine h.tables n _ size _ _ (fun i => h.order.threshold_value _) ⟨vr,?_⟩
  intro i j ne
  exact (h.weights.light_iff_pairs h.order vert).mp light _
    (U.equivFin.symm i).property _ (U.equivFin.symm j).property (inj.ne ne)

theorem edgesOn_small (U : Finset M) (vert : ∀ x ∈ U, Vertex (n-1) x)
    (light : LightSet (n-1) (U : Set M)) (size : U.card ≤ (n+1)*width n) :
    (edgesOn h n U).card ≤ n := by
  obtain ⟨k,hk,_,_,s,_,_,_,_,read⟩ := light_table h U vert light size
  let im := fun j => (s j).image (index U)
  suffices sub : edgesOn h n U ⊆ univ.image im by
    exact (card_le_card sub).trans (card_image_le.trans (by simpa using hk))
  intro A ha
  obtain ⟨sub,a,edge,rfl⟩ := (mem_edgesOn h).mp ha
  let b : Fin (width n) → Fin U.card := fun i =>
    U.equivFin ⟨a i,sub (mem_image_of_mem a (mem_univ i))⟩
  have hcomp : index U ∘ b = a := by funext i; simp [index,b]
  have readEdge : readTable (index U) (thresholds h n) (fun _ => b) (first n) (first n) := by
    simp only [readTable, hcomp]
    exact edge
  obtain ⟨c,hc,_,_⟩ := (read _ _ _).mp readEdge
  refine mem_image.mpr ⟨c 0,mem_univ _,?_⟩
  simp only [im, ← hc 0, image_image, hcomp]

theorem edgesOn_bound (U : Finset M) (vert : ∀ x ∈ U, Vertex (n-1) x)
    (light : LightSet (n-1) (U : Set M)) : (edgesOn h n U).card ≤ n := by
  apply Supports.Block.bound_of_trace_bound (s := id) (fun _ a => edge_width h a)
  intro T sub small
  have tu : T ⊆ U :=
    sub.trans (biUnion_subset.mpr fun _ a => ((mem_edgesOn h).mp a).1)
  have lt : LightSet (n-1) (T : Set M) :=
    fun _ hx _ hy => light _ (tu hx) _ (tu hy)
  refine (card_le_card ?_).trans (edgesOn_small h T (fun _ hx => vert _ (tu hx)) lt small)
  intro A ha
  have ha' := mem_filter.mp ha
  exact (mem_edgesOn h).mpr ⟨ha'.2, ((mem_edgesOn h).mp ha'.1).2⟩

/-- Test a large light set on the support of its edges. Isolated vertices
are irrelevant. The resulting table comes from an admissible block. -/
theorem supported_table (U : Finset M) (vert : ∀ x ∈ U, Vertex (n-1) x)
    (light : LightSet (n-1) (U : Set M)) :
    let W := (edgesOn h n U).biUnion id
    W ⊆ U ∧ edgesOn h n W = edgesOn h n U ∧
      Permitted admitted (readTable (index W) (thresholds h n)) := by
  let W := (edgesOn h n U).biUnion id
  have wu : W ⊆ U := biUnion_subset.mpr fun _ a => ((mem_edgesOn h).mp a).1
  refine ⟨wu, ?_, light_table h W (fun _ hx => vert _ (wu hx))
    (fun _ hx _ hy => light _ (wu hx) _ (wu hy)) ?_⟩
  · ext A
    constructor
    · intro ha
      obtain ⟨sub,b⟩ := (mem_edgesOn h).mp ha
      exact (mem_edgesOn h).mpr ⟨sub.trans wu,b⟩
    · intro ha
      exact (mem_edgesOn h).mpr ⟨subset_biUnion_of_mem id ha,((mem_edgesOn h).mp ha).2⟩
  · refine card_biUnion_le.trans ?_
    simp only [id_eq]
    rw [sum_congr (rfl : edgesOn h n U = _) (fun _ ha => edge_width h ha), sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((edgesOn_bound h U vert light).trans (Nat.le_succ _))

end VCSimpler.FO.Auxiliary
