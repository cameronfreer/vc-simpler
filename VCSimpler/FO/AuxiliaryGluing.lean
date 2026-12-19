module

public import VCSimpler.FO.AuxiliaryPieces

/-! # Gluing the numerical tables and the transport laws

Mixed pairs have the greatest weight. This keeps every light family in
one piece and makes the weight inequality automatic on mixed inputs.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction

open FirstOrder FirstOrder.Language Restriction

variable {A B M : Type} [lang.Structure M] {h k n : ℕ} {f : A → M} {g : B → M}

/-- The local rules to check before applying the table and transport tests. -/
structure Frame (h : ℕ) (M : Type) [lang.Structure M] : Prop where
  order : FiniteOrderLaws h M
  nodes : NodeLaws M
  weights : WeightLaws M
  typing : RowTyping M
  maps : ∀ (n : ℕ) [NeZero n], n < h → MapLaws n M
  height : ∀ i (x : M), Threshold i x → i ≤ h

theorem Piece.closed (P : Piece k f) (F : Frame h M) (le : k ≤ h) :
    ClosedThrough k (Set.range f) :=
  closed_of_unique (fun i hi => F.order.singleton i (hi.trans le)) F.nodes F.weights
    (fun i _ hi => F.maps i (lt_of_lt_of_le hi le)) P.finite

structure Gluing (h k : ℕ) (f : A → M) (g : B → M) (top : M) : Prop extends Frame h M where
  le : k ≤ h
  left : Piece h f
  right : Piece k g
  maximal : ∀ v, ¬ Below top v
  heavy : ∀ s, Threshold 0 s → s ≠ top
  vertex : ∀ i (x : M), Vertex i x → x ∈ Set.range f ∨ i < k ∧ x ∈ Set.range g
  mixed : ∀ i (x y : M), Vertex i x → Vertex i y → x ∉ Set.range f → y ∉ Set.range g →
    Weight i x y top
  transfers : ∀ n [NeZero n], n < h → ∀ z a y, DefinedTransfer n z a y →
    (z ∈ Set.range f ∧ Set.range a ⊆ Set.range f) ∨
      (n < k ∧ z ∈ Set.range g ∧ Set.range a ⊆ Set.range g)

namespace Gluing

variable {top : M} (G : Gluing h k f g top)
include G

theorem place {S : Set M} (V : ∀ x ∈ S, Vertex n x)
    (light : top ∉ weightValues n S) :
    S ⊆ Set.range f ∨ n < k ∧ S ⊆ Set.range g := by
  by_cases left : S ⊆ Set.range f
  · exact .inl left
  obtain ⟨x,hx,hxf⟩ := Set.not_subset.mp left
  refine .inr ⟨((G.vertex _ _ (V x hx)).resolve_left hxf).1, ?_⟩
  intro y hy
  by_contra hyg
  exact light (.inr ⟨x,hx,y,hy,G.mixed _ x y (V x hx) (V y hy) hxf hyg⟩)

theorem light {S : Set M} {s : M} (hs : Threshold 0 s)
    (edges : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Weight n x y s) :
    top ∉ weightValues n S := by
  rintro (ht | ⟨x,hx,y,hy,e⟩)
  · exact G.heavy _ ht rfl
  · exact G.heavy _ hs (G.weights.unique _ _ _ _ _
      (edges _ hx _ hy (G.weights.typed _ _ _ _ e).2.2.1) e)

theorem tables : TableLaws admitted M := by
  intro n m nz bound x t ht l
  have nh : n ≤ h := G.height _ _ (ht (Fin.last n))
  have v : ∀ y ∈ Set.range x, Vertex (n-1) y := by rintro _ ⟨i,rfl⟩; exact l.1 i
  have small : top ∉ weightValues (n-1) (Set.range x) := by
    refine G.light (ht 0) ?_
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact l.2 i j (fun e => ne (congrArg x e))
  rcases G.place v small with sub | ⟨lt,sub⟩
  · exact G.left.table G.order nh nh bound x t ht l sub
  · exact G.right.table G.order (by omega) nh bound x t ht l sub

theorem place_transfer [NeZero n] {S : Set M} {z : M} (nh : n < h)
    (covered : ∀ x ∈ S, ∃ a y, DefinedTransfer n z a y ∧ x ∈ Set.range a)
    (ne : S.Nonempty) (small : top ∉ weightValues (n-1) S) :
    (z ∈ Set.range f ∧ S ⊆ Set.range f) ∨ (n < k ∧ z ∈ Set.range g ∧ S ⊆ Set.range g) := by
  have v : ∀ x ∈ S, Vertex (n-1) x := by
    intro x hx
    obtain ⟨a,y,tr,i,rfl⟩ := covered x hx
    obtain ⟨_,_,_,ac,_⟩ := (G.maps n nh).typed z a y tr.1
    exact ac.2.1 i
  by_cases hz : z ∈ Set.range f
  · rcases G.place v small with sub | ⟨lt,sub⟩
    · exact .inl ⟨hz,sub⟩
    by_cases hz' : n < k ∧ z ∈ Set.range g
    · exact .inr ⟨hz'.1,hz'.2,sub⟩
    refine .inl ⟨hz,fun x hx => ?_⟩
    obtain ⟨a,y,tr,mem⟩ := covered x hx
    exact ((G.transfers _ nh z a y tr).resolve_right (fun h => hz' ⟨h.1,h.2.1⟩)).2 mem
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨a,y,tr,_⟩ := covered x hx
    obtain ⟨lt,mem,_⟩ := (G.transfers _ nh z a y tr).resolve_left (fun h => hz h.1)
    refine .inr ⟨lt,mem,fun w hw => ?_⟩
    obtain ⟨b,r,tr',mem'⟩ := covered w hw
    exact ((G.transfers _ nh z b r tr').resolve_left (fun h => hz h.1)).2.2 mem'


theorem mapWeights [NeZero n] (nh : n < h) : MapWeightLaws n M := by
  intro z a b y r left right u v src dst uv
  have pos : 0 < width n := Nat.mul_pos (NeZero.pos _) (Nat.factorial_pos _)
  have small : top ∉ weightValues (n-1) (Set.range a ∪ Set.range b) := by
    intro mem
    have ot : InOrder top := by
      rcases mem with t | ⟨x,_,w,_,e⟩
      · exact G.order.threshold_mem _ _ t
      · exact (G.weights.typed _ _ _ _ e).2.2.2
    rcases G.order.linear u top (G.order.typed _ _ uv).1 ot with eq | lt | gt
    · exact G.maximal _ (eq ▸ uv)
    · exact src.2 top mem lt
    · exact G.maximal _ gt
  have cover : ∀ x ∈ Set.range a ∪ Set.range b, ∃ w q, DefinedTransfer n z w q ∧ x ∈ Set.range w := by
    rintro x (ha | hb)
    · exact ⟨a,y,left,ha⟩
    · exact ⟨b,r,right,hb⟩
  rcases G.place_transfer nh cover ⟨_, .inl (Set.mem_range_self ⟨0,pos⟩)⟩ small with
    ⟨hz,s⟩ | ⟨nk,hz,s⟩
  · exact G.left.pair_weights nh (G.left.closed G.toFrame le_rfl) hz (Set.union_subset_iff.mp s).1
      (Set.union_subset_iff.mp s).2 left right src dst uv
  · exact G.right.pair_weights nk (G.right.closed G.toFrame G.le) hz (Set.union_subset_iff.mp s).1
      (Set.union_subset_iff.mp s).2 left right src dst uv

theorem blocks [NeZero n] (nh : n < h) : MapBlockLaws n M := by
  intro z t s a y hs ht tr light
  have pos : 0 < width n := Nat.mul_pos (NeZero.pos _) (Nat.factorial_pos _)
  let S := Set.range (Function.uncurry a)
  have cover : ∀ x ∈ S, ∃ b r, DefinedTransfer n z b r ∧ x ∈ Set.range b := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨a i,y i,tr i,Set.mem_range_self j⟩
  have small : top ∉ weightValues (n-1) S := by
    refine G.light hs ?_
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact light i j
  rcases G.place_transfer nh cover ⟨_, Set.mem_range_self (0,⟨0,pos⟩)⟩ small with
    ⟨hz,sub⟩ | ⟨nk,hz,sub⟩
  · exact G.left.blocks_of G.order G.typing nh nh (G.left.closed G.toFrame le_rfl)
      hz (fun i j => sub (Set.mem_range_self (i,j))) hs ht tr light
  · exact G.right.blocks_of G.order G.typing nk nh (G.right.closed G.toFrame G.le)
      hz (fun i j => sub (Set.mem_range_self (i,j))) hs ht tr light

theorem finite : FiniteLaws h M MapBlockLaws :=
  ⟨G.order,G.nodes,G.weights,G.typing,G.tables,G.maps,
    fun _ _ nh => G.mapWeights nh, fun _ _ nh => G.blocks nh⟩

end Gluing
end VCSimpler.FO.Auxiliary.Construction
