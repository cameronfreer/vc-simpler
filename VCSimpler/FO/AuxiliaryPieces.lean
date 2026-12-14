module

public import VCSimpler.FO.AuxiliaryRestriction

/-! # Checking a diagram on its closed pieces

Light vertex families and transported light families only need to occur
inside one piece. The order values in a row are forced by thresholds.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction

open FirstOrder FirstOrder.Language Restriction

variable {A M : Type} [lang.Structure M] {h k n : ℕ} {f : A → M}

structure Piece (k : ℕ) (f : A → M) : Prop where
  inj : Function.Injective f
  finite : letI := (diagram k f).model; FiniteLaws k A MapBlockLaws

namespace Piece

variable (P : Piece k f)
include P

theorem threshold (o : FiniteOrderLaws h M) {i : ℕ} (ik : i ≤ k) (ih : i ≤ h)
    {x : M} (hx : Threshold i x) : x ∈ Set.range f := by
  let _ := (diagram k f).model
  obtain ⟨a,ha,_⟩ := P.finite.order.singleton _ ik
  exact ⟨a,(o.singleton _ ih).unique ((threshold_iff k f _ _).mp ha).2 hx⟩

theorem table (o : FiniteOrderLaws h M) {n m : ℕ} [NeZero n]
    (nk : n ≤ k) (nh : n ≤ h) (bound : m ≤ (n+1)*width n)
    (x : Fin m → M) (t : Fin (n+1) → M)
    (ht : ∀ i, Threshold i.val (t i)) (light : Light (n-1) x (t 0))
    (sub : Set.range x ⊆ Set.range f) : Permitted admitted (readTable x t) := by
  let _ := (diagram k f).model
  obtain ⟨a,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp sub
  have th (i : Fin (n+1)) : t i ∈ Set.range f :=
    P.threshold o ((Nat.le_of_lt_succ i.isLt).trans nk)
      ((Nat.le_of_lt_succ i.isLt).trans nh) (ht i)
  choose u hu using th
  have eq : t = f ∘ u := funext fun i => (hu i).symm
  subst t
  rw [← readTable_eq nk f a u]
  have pos := NeZero.pos n
  exact P.finite.tables n m bound a u
    (fun i => (threshold_iff k f _ _).mpr ⟨(Nat.le_of_lt_succ i.isLt).trans nk,ht i⟩)
    ⟨fun i => (vertex_iff k f _ _).mpr ⟨by omega,light.1 i⟩,
      fun i j ne => (weight_iff k f _ _ _ _).mpr ⟨by omega,light.2 i j ne⟩⟩

theorem typing [NeZero n] (a : Family n (width n) A) (u v : A)
    (nk : n ≤ k) (o : FiniteOrderLaws h M)
    (r : Row n (fun i => f ∘ a i) (f u) (f v)) :
    RowTyped n (fun i => f ∘ a i) (f u) (f v) := by
  let _ := (diagram k f).model
  have b := P.finite.typing n a u v ((row_iff k f n a u v).mpr ⟨nk,r⟩)
  obtain ⟨i,lo,hi,hi'⟩ := b.grade
  obtain ⟨j,lo',hi'',hj⟩ := b.entry
  refine ⟨fun i j => ((vertex_iff k f _ _).mp (b.vertex i j)).2,?_,
    ⟨i,lo,hi,((threshold_iff k f _ _).mp hi').2⟩,
    ⟨j,lo',hi'',((threshold_iff k f _ _).mp hj).2⟩⟩
  intro t ht i j p q ne
  obtain ⟨w,rfl⟩ := P.threshold o (Nat.zero_le _) (Nat.zero_le _) ht
  exact ((weight_iff k f _ _ _ _).mp
    (b.light w ((threshold_iff k f _ _).mpr ⟨Nat.zero_le _,ht⟩) i j p q
      (fun he => ne (congrArg _ he)))).2

theorem row_closed (o : FiniteOrderLaws h M) (typ : RowTyping M) [NeZero n]
    (nk : n ≤ k) (nh : n ≤ h) {a : Family n (width n) M} {u v : M} (r : Row n a u v) :
    u ∈ Set.range f ∧ v ∈ Set.range f := by
  obtain ⟨_,_,le,hu⟩ := (typ _ _ _ _ r).grade
  obtain ⟨_,_,le',hv⟩ := (typ _ _ _ _ r).entry
  exact ⟨P.threshold o (le.trans nk) (le.trans nh) hu,
    P.threshold o (le'.trans nk) (le'.trans nh) hv⟩

theorem blocks (o : FiniteOrderLaws h M) (typ : RowTyping M) [NeZero n]
    (nk : n < k) (nh : n < h) (z : A) (s t : M)
    (a : Family n (width n) A) (y : Family n (width (n+1)) A)
    (hs : Threshold 0 s) (ht : Threshold 1 t)
    (tr : ∀ i, DefinedTransfer n (f z) (f ∘ a i) (f ∘ y i))
    (light : ∀ i j : Fin n × Fin (width n), f (Function.uncurry a i) ≠ f (Function.uncurry a j) →
      Weight (n-1) (f (Function.uncurry a i)) (f (Function.uncurry a j)) s) :
    BlockTransport n (f z) t (fun i => f ∘ a i) (fun i => f ∘ y i) ∧
      ∀ u v, Row n (fun i => f ∘ a i) u v ↔ Row (n+1) (Family.pad (fun i => f ∘ y i)) u v := by
  let _ := (diagram k f).model
  obtain ⟨s,rfl⟩ := P.threshold o (Nat.zero_le _) (Nat.zero_le _) hs
  obtain ⟨t,rfl⟩ := P.threshold o (by omega) (by omega) ht
  obtain ⟨⟨src,dst,eq⟩,rows⟩ := P.finite.blocks n nk z t s a y
    ((threshold_iff k f _ _).mpr ⟨by omega,hs⟩) ((threshold_iff k f _ _).mpr ⟨by omega,ht⟩)
    (fun i => (defined_iff P.inj nk z _ _).mpr (tr i))
    (fun i j ne => (weight_iff k f _ _ _ _).mpr ⟨by omega,light i j (P.inj.ne ne)⟩)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro g hg
    obtain ⟨b,hb⟩ := src g ((edge_iff nk.le f _ t).mpr hg)
    exact ⟨b,((transfer_iff k f n z _ _).mp hb).2⟩
  · intro g hg
    obtain ⟨b,hb⟩ := dst g ((edge_iff (Nat.succ_le_of_lt nk) f _ t).mpr hg)
    exact ⟨b,((transfer_iff k f n z _ _).mp hb).2⟩
  · intro i he
    rw [Set.range_comp,Set.range_comp] at he ⊢
    exact congrArg (Set.image f) (eq i (P.inj.image_injective he))
  · intro u v
    have lift (b c : A) : Row n (fun i => f ∘ a i) (f b) (f c) ↔
        Row (n+1) (Family.pad (fun i => f ∘ y i)) (f b) (f c) := by
      exact ((row_iff k f n a b c).trans (and_iff_right nk.le)).symm.trans
        ((rows b c).trans ((row_iff k f (n+1) (Family.pad y) b c).trans
          (and_iff_right (Nat.succ_le_of_lt nk))))
    constructor
    · intro hu
      obtain ⟨⟨b,rfl⟩,⟨c,rfl⟩⟩ := P.row_closed o typ nk.le nh.le hu
      exact (lift b c).mp hu
    · intro hu
      obtain ⟨⟨b,rfl⟩,⟨c,rfl⟩⟩ := P.row_closed o typ (Nat.succ_le_of_lt nk)
        (Nat.succ_le_of_lt nh) hu
      exact (lift b c).mpr hu


theorem blocks_of (o : FiniteOrderLaws h M) (typ : RowTyping M) [NeZero n]
    (nk : n < k) (nh : n < h) (closed : ClosedThrough k (Set.range f))
    {z s t : M} {a : Family n (width n) M} {y : Family n (width (n+1)) M}
    (hz : z ∈ Set.range f) (ha : ∀ i j, a i j ∈ Set.range f)
    (hs : Threshold 0 s) (ht : Threshold 1 t)
    (tr : ∀ i, DefinedTransfer n z (a i) (y i))
    (light : ∀ i j : Fin n × Fin (width n), Function.uncurry a i ≠ Function.uncurry a j →
      Weight (n-1) (Function.uncurry a i) (Function.uncurry a j) s) :
    BlockTransport n z t a y ∧ ∀ u v, Row n a u v ↔ Row (n+1) (Family.pad y) u v := by
  have hy (i) (j) : y i j ∈ Set.range f :=
    closed.transfer n nk z hz (a i) (Set.range_subset_iff.mpr (ha i)) (y i) (tr i).1
      (Set.mem_range_self _)
  choose b hb using ha
  choose r hr using hy
  have ae : a = fun i => f ∘ b i := funext fun i => (funext (hb i)).symm
  have ye : y = fun i => f ∘ r i := funext fun i => (funext (hr i)).symm
  obtain ⟨w,rfl⟩ := hz
  subst a y
  exact P.blocks o typ nk nh w s t b r hs ht tr light

theorem pair_weights [NeZero n] (nk : n < k) (closed : ClosedThrough k (Set.range f))
    {z u v : M} {a b : Fin (width n) → M} {y r : Fin (width (n+1)) → M}
    (hz : z ∈ Set.range f) (ha : Set.range a ⊆ Set.range f) (hb : Set.range b ⊆ Set.range f)
    (left : DefinedTransfer n z a y) (right : DefinedTransfer n z b r)
    (src : SetWeight (n-1) (Set.range a ∪ Set.range b) u)
    (dst : SetWeight n (Set.range y ∪ Set.range r) v) : ¬ Below u v := by
  have hy := closed.transfer n nk z hz a ha y left.1
  have hr := closed.transfer n nk z hz b hb r right.1
  obtain ⟨i,rfl⟩ := closed.setWeight (by omega : n-1 < k) (Set.union_subset ha hb) src
  obtain ⟨j,rfl⟩ := closed.setWeight nk (Set.union_subset hy hr) dst
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨a,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp ha
  obtain ⟨b,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp hb
  obtain ⟨y,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp hy
  obtain ⟨r,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp hr
  simp only [Set.range_comp,← Set.image_union] at src dst
  let _ := (diagram k f).model
  exact fun h => P.finite.mapWeights n nk z a b y r
    ((defined_iff P.inj nk _ _ _).mpr left) ((defined_iff P.inj nk _ _ _).mpr right) i j
    ((setWeight_iff P.inj closed (by omega : n-1 < k) _ _).mpr src)
    ((setWeight_iff P.inj closed nk _ _).mpr dst) ((below_iff k f _ _).mpr h)

end Piece
end VCSimpler.FO.Auxiliary.Construction
