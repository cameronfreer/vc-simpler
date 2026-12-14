module

public import VCSimpler.FO.AuxiliarySurvival

/-! # Preservation of subblocks and table entries under stable maps

For a light family of edges, its closure consists of the edges supported
on its vertex union. The S4 clauses work in both directions on this
closure. All choices of orderings of the individual edges give the same
transport. -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {n : ℕ} [NeZero n] {z : M} {U V A B : Finset M}

variable (l : Laws M)

include l in
theorem Moves.listed (m : Moves n z A B) (a : Fin (width n) → M)
    (b : Fin (width (n+1)) → M) (ha : univ.image a = A) (hb : univ.image b = B) :
    DefinedTransfer n z a b := by
  obtain ⟨x,y,d,rfl,rfl⟩ := m
  have inj {k : ℕ} {r s : Fin k → M} (hr : Function.Injective r)
      (e : univ.image s = univ.image r) : Function.Injective s := by
    have h : (univ.image s).card = (univ : Finset (Fin k)).card := by
      rw [e,card_image_of_injective _ hr]
    exact fun _ _ he => card_image_iff.mp h (mem_univ _) (mem_univ _) he
  obtain ⟨σ,rfl⟩ := perm_of_image (inj (source l d).2.2 ha) ha.symm
  obtain ⟨τ,rfl⟩ := perm_of_image (inj (target l d).2.2 hb) hb.symm
  refine ⟨(l.maps n).perm z x y d.1 σ τ,fun h => d.2 ?_⟩
  funext i
  simpa using congrFun h (τ.symm i)

omit [lang.Structure M] [DecidableEq M] [NeZero n] in
private theorem family_range {m : ℕ} (x : Family n m M) :
    Set.range (Function.uncurry x) = ⋃ i, Set.range (x i) := by
  ext a
  simp [Set.mem_range]

include l in
theorem Moves.test {x : Family n (width n) M} {y : Family n (width (n+1)) M}
    (vert : ∀ t ∈ U, Vertex (n-1) t) (light : LightSet (n-1) (U : Set M))
    (sub : ∀ i, univ.image (x i) ⊆ U)
    (moves : ∀ i, Moves n z (univ.image (x i)) (univ.image (y i))) :
    BlockTransport n z (l.order.value 1) x y ∧
    ∀ u v, Row n x u v ↔ Row (n+1) (Family.pad y) u v := by
  refine l.blocks n z _ _ x y (l.order.threshold_value _) (l.order.threshold_value _)
    (fun i => (moves i).listed l _ _ rfl rfl) ?_
  rintro ⟨i,j⟩ ⟨p,q⟩ ne
  exact (l.weights.light_iff_pairs l.order vert).mp light _
    (sub i (mem_image_of_mem _ (mem_univ j))) _ (sub p (mem_image_of_mem _ (mem_univ q))) ne

/-- An isomorphism of the edge sets induced by the actual map. -/
structure Stable (n : ℕ) [NeZero n] (z : M) (U V : Finset M) where
  e : ↥(edgesOn l.toLocalLaws n U) ≃ ↥(edgesOn l.toLocalLaws (n+1) V)
  moves : ∀ A B, Moves n z A.val B.val ↔ e A = B
  vert : ∀ x ∈ U, Vertex (n-1) x
  light : LightSet (n-1) (U : Set M)

namespace Stable
variable {l} (p : Stable l n z U V)

abbrev E (l : Laws M) (n : ℕ) [NeZero n] (U : Finset M) :=
  ↥(edgesOn l.toLocalLaws n U)

theorem entry (A : E l n U) : Moves n z A (p.e A) :=
  (p.moves A (p.e A)).mpr rfl

theorem rows {x : Family n (width n) M} {y : Family n (width (n+1)) M}
    (a : Fin n → E l n U)
    (ha : ∀ i, univ.image (x i) = (a i).val)
    (hb : ∀ i, univ.image (y i) = (p.e (a i)).val) :
    ∀ u v, Row n x u v ↔ Row (n+1) (Family.pad y) u v := by
  refine (Moves.test l (z := z) (x := x) (y := y) p.vert p.light ?_ ?_).2
  · intro i
    rw [ha]
    exact ((mem_edgesOn _).mp (a i).property).1
  · intro i
    rw [ha,hb]
    exact p.entry (a i)

private theorem support_test (a : Fin n → E l n U) (A : E l n U) :
    ((A.val : Set M) ⊆ ⋃ i, ((a i).val : Set M)) ↔
      (((p.e A).val : Set M) ⊆ ⋃ i, ((p.e (a i)).val : Set M)) := by
  have entries (i) : ∃ x y, DefinedTransfer n z x y ∧
      univ.image x = (a i).val ∧ univ.image y = (p.e (a i)).val := p.entry (a i)
  choose x y d hx hy using entries
  have sx (i) : univ.image (x i) ⊆ U := (hx i).symm ▸ ((mem_edgesOn _).mp (a i).property).1
  obtain ⟨⟨first,second,_⟩,_⟩ := Moves.test l (z := z) (x := x) (y := y)
    p.vert p.light sx (fun i => ⟨_,_,d i,rfl,rfl⟩)
  obtain ⟨r,t,m,hr,ht⟩ := p.entry A
  have ux : (⋃ i, ((a i).val : Set M)) = Set.range (Function.uncurry x) := by
    rw [family_range]
    simp only [← hx,range_image]
  have uy : (⋃ i, ((p.e (a i)).val : Set M)) = Set.range (Function.uncurry y) := by
    rw [family_range]
    simp only [← hy,range_image]
  rw [ux,uy,← hr,← ht,range_image,range_image]
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (Family.supported_iff x r).mp h
    obtain rfl := hf.symm
    obtain ⟨g,tr⟩ := first f (source l m).1
    obtain ⟨τ,eq⟩ := (l.maps n).unique _ _ _ _ m.1 tr
    have sup : Family.supported y (Family.select y g) := (Family.supported_iff ..).mpr ⟨g,rfl⟩
    unfold Family.supported at sup
    rwa [eq, Set.range_comp, Equiv.range_eq_univ, Set.image_univ] at sup
  · intro h
    obtain ⟨g,hg⟩ := (Family.supported_iff y t).mp h
    obtain rfl := hg.symm
    obtain ⟨f,tr⟩ := second g (target l m).1
    have tf := ((l.maps n).defined_iff l.order).mpr ⟨tr,target l m⟩
    have sup : Family.supported x (Family.select x f) := (Family.supported_iff ..).mpr ⟨f,rfl⟩
    have sub : Set.range (Function.uncurry x) ⊆ (U : Set M) := by
      rw [family_range]
      exact Set.iUnion_subset fun i => (sub_image _).mp (sx i)
    let C : E l n U := ⟨_,(mem_edgesOn _).mpr
      ⟨(sub_image _).mpr (Set.Subset.trans sup sub),_,(source l tf).1,rfl⟩⟩
    have e : p.e C = p.e A := (p.moves C (p.e A)).mp ⟨_,_,tf,rfl,ht⟩
    have eq := congrArg Subtype.val (p.e.injective e)
    change univ.image (Family.select x f) = A.val at eq
    rw [← range_image,hr,← eq,range_image]
    exact sup

/-- A family generates exactly those edges supported on its vertices.
This test works for any family, including the empty one. -/
def generated (P : Set (E l n U)) (A : E l n U) :=
  (A.val : Set M) ⊆ ⋃ i ∈ P, (i.val : Set M)

theorem generated_iff (P : Set (E l n U)) (A : E l n U) :
    generated P A ↔ generated (l := l) (n := n+1) (U := V) (p.e '' P) (p.e A) := by
  classical
  by_cases ne : P.Nonempty
  · let _ := ne.to_subtype
    let F := edgesOn l.toLocalLaws n U
    have bound : F.card ≤ n := edgesOn_bound l.toLocalLaws U p.vert p.light
    let emb : P ↪ Fin n :=
      (Function.Embedding.subtype _).trans (F.equivFin.toEmbedding.trans (Fin.castLEEmb bound))
    let a (i) : E l n U := (Function.invFun emb i).val
    have ra : Set.range a = P := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact (Function.invFun emb i).property
      · intro h
        exact ⟨emb ⟨x,h⟩,congrArg Subtype.val (Function.leftInverse_invFun emb.injective _)⟩
    rw [← ra,generated,generated,← Set.range_comp,Set.biUnion_range,Set.biUnion_range]
    exact p.support_test a A
  · have empty (m : ℕ) [NeZero m] {W : Finset M} (a : E l m W) :
        ¬ generated ∅ a := by
      have pos : 0 < a.val.card := by
        rw [edge_width l.toLocalLaws a.property]
        exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.factorial_pos _)
      obtain ⟨x,hx⟩ := card_pos.mp pos
      intro h
      have := h hx
      simp at this
    rw [Set.not_nonempty_iff_eq_empty.mp ne,Set.image_empty]
    exact iff_of_false (empty n A) (empty (n+1) (p.e A))

def Closed (P : Set (E l n U)) := ∀ A, generated P A → A ∈ P

theorem closed_iff (P : Set (E l n U)) : Closed P ↔ Closed (l := l) (n := n+1) (U := V) (p.e '' P) := by
  constructor
  · intro h B hb
    obtain ⟨A,rfl⟩ := p.e.surjective B
    exact ⟨A,h A ((p.generated_iff P A).mpr hb),rfl⟩
  · intro h A ha
    obtain ⟨B,hb,eq⟩ := h (p.e A) ((p.generated_iff P A).mp ha)
    exact p.e.injective eq ▸ hb

end Stable

/-- The isomorphisms in the stable tail preserve closed sets and every
row test, via Stable.closed_iff and Stable.rows. -/
theorem stable_tail (cofinal : l.order.Cofinal) (start : ℕ) (z : ℕ → M)
    (base : ∀ x ∈ U, Vertex start x) :
    ∃ W : ℕ → Finset M, W 0 = U ∧
      (∀ i, Step (start+i+1) (z i) (W i) (W (i+1))) ∧
      ∃ k, ∀ i ≥ k, Nonempty (Stable l (start+i+1) (z i) (W i) (W (i+1))) := by
  obtain ⟨W,rfl,hw,k,hk⟩ := propagation l cofinal start z base
  refine ⟨W,rfl,hw,k,fun i hi => ?_⟩
  obtain ⟨light,⟨e,he⟩,_⟩ := hk i hi
  refine ⟨⟨e,he,?_,light⟩⟩
  cases i with
  | zero => exact base
  | succ i => exact Step.vertices (n := start+i+1) l (hw i)

end VCSimpler.FO.Auxiliary.Survival
