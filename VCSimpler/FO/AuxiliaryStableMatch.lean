module

public import VCSimpler.FO.AuxiliaryDisjointBlock
public import VCSimpler.FO.AuxiliaryExceptionTail
public import Mathlib.Data.Finset.Sum

/-! # Matching vertices of two realizations of a survivor block -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open Finset UnsignedCode FirstOrder FirstOrder.Language
open scoped Classical

namespace DisjointBlock.Presentation

variable {M N : Type} [DecidableEq M] [DecidableEq N] {k n : ℕ}
  {s : Fin k → Finset M} {t : Fin k → Finset N} {p : Data (Fin k)}
  {U : Finset M} {V : Finset N}

private abbrev Pad (n k : ℕ) := Fin (Nat.factorial (n+1-k))

private def padded (U : Finset M) (n k : ℕ) := U.disjSum (univ : Finset (Pad n k))

private theorem pad (h : Presentation n p s) (hu : univ.biUnion s = U) :
    Supports.Block n (fun i => (s i).image (Sum.inl : M → M ⊕ Pad n k))
      univ (univ.filter p.part) (padded U n k) := by
  let f := (Sum.inl : M → M ⊕ Pad n k)
  have g := h.push (x := f) Sum.inl_injective
  have mem (A) : A ∈ univ.filter p.part ↔ p.part A := by simp
  have sub (i) : (s i).image f ⊆ padded U n k := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact inl_mem_disjSum.mpr (hu ▸ mem_biUnion.mpr ⟨i,mem_univ _,hv⟩)
  apply Supports.Block.of_factorial (by simpa using h.bound) _
    (fun i _ => sub i) (fun i _ => g.card i) _ (fun A ha => g.size A ((mem A).mp ha))
  · have eq := h.size _ h.admissible.laws.whole
    rw [hu,card_univ,Fintype.card_fin] at eq
    rw [padded,card_disjSum,card_univ,Fintype.card_fin,eq]
    exact Nat.sub_add_cancel (Nat.factorial_le (Nat.sub_le _ _))
  · intro A
    rw [mem]
    constructor
    · intro ha
      refine ⟨A.biUnion (fun i => (s i).image f),biUnion_subset.mpr (fun i _ => sub i),?_⟩
      ext i
      exact ⟨fun hi => (g.part A).mp ha i (Supports.mem_trace.mp hi).2,
        fun hi => Supports.mem_trace.mpr ⟨mem_univ _,subset_biUnion_of_mem (fun i => (s i).image f) hi⟩⟩
    · rintro ⟨W,_,eq⟩
      exact (g.trace_iff A).mpr ⟨W,eq⟩

/-- Factorial uniqueness on the actual vertex unions. Padding places
cannot be paired with a vertex incident to any edge. -/
theorem unique (h : Presentation n p s) (g : Presentation n p t)
    (hu : univ.biUnion s = U) (hv : univ.biUnion t = V) :
    ∃ e : ↥U ≃ ↥V, ∀ i, ∀ x : U, x.val ∈ s i ↔ (e x).val ∈ t i := by
  obtain ⟨b,hb⟩ := (pad h hu).unique (pad g hv)
  let j (x : U) : ↥(padded U n k) := ⟨Sum.inl x.val,inl_mem_disjSum.mpr x.property⟩
  have hit (x : U) : ∃ y : V, (b (j x)).val = Sum.inl y.val := by
    have hx := (Finset.ext_iff.mp hu x.val).mpr x.property
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,eq⟩ := mem_image.mp ((hb i hi (j x)).mp (mem_image_of_mem _ mem))
    exact ⟨⟨y,by rw [← hv]; exact mem_biUnion.mpr ⟨i,hi,hy⟩⟩,eq.symm⟩
  choose e he using hit
  have inj : Function.Injective e := by
    intro x y eq
    have a : j x = j y := b.injective (Subtype.ext (by rw [he,he,eq]))
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val a))
  have card : Fintype.card U = Fintype.card V := by
    rw [Fintype.card_coe,Fintype.card_coe,← hu,← hv,h.size _ h.admissible.laws.whole,
      g.size _ h.admissible.laws.whole]
  refine ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨inj,card⟩),?_⟩
  intro i x
  have a := hb i (mem_univ _) (j x)
  rw [he] at a
  change x.val ∈ s i ↔ (e x).val ∈ t i
  simpa [j] using a

end DisjointBlock.Presentation


namespace Survival.StableMatch

open TableCode (mask)

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  [DecidableEq M] [DecidableEq N] {k n : ℕ} [NeZero n]
  {A : Laws M} {B : Laws N} {p : Data (Fin k)}
  {s : Fin k → Finset M} {t : Fin k → Finset N} {U : Finset M} {V : Finset N}

/-- A block in common edge coordinates, including all negative row facts. -/
structure Realized (A : Laws M) (n : ℕ) [NeZero n] (p : Data (Fin k))
    (s : Fin k → Finset M) (U : Finset M) : Prop where
  support : DisjointBlock.Presentation n p s
  cover : univ.biUnion s = U
  vertices : ∀ x ∈ U, Vertex (n-1) x
  light : LightSet (n-1) (U : Set M)
  read : ∀ a : Fin n → Fin (width n) → M, (∀ j, univ.image (a j) ⊆ U) →
    ∀ u v, Row n a u v ↔ ∃ b : Fin n → Fin k,
      (∀ j, univ.image (a j) = s (b j)) ∧ u = A.order.value (p.grade (mask b)) ∧
        v = A.order.value (p.row (mask b) (b 0))

theorem of_decoded {W : Finset M} (D : DecodedBlock A.toLocalLaws n W)
    (e : UnsignedCode.Embedding p D.p) (eq : ∀ i, D.actual (e i) = s i)
    (cover : univ.biUnion s = U) (vertices : ∀ x ∈ U, Vertex (n-1) x)
    (light : LightSet (n-1) (U : Set M)) : Realized A n p s U := by
  obtain rfl : s = D.actual ∘ e := (funext eq).symm
  have pres : DisjointBlock.Presentation n D.p D.actual :=
    ⟨D.bound,D.admissible,D.actual.injective,fun i => edge_width _ (D.actual_mem i),
      D.part,D.size⟩
  have sub : U ⊆ W := by
    rw [← cover]
    exact biUnion_subset.mpr fun i _ => ((mem_edgesOn _).mp (D.actual_mem (e i))).1
  refine ⟨pres.restrict e,cover,vertices,light,?_⟩
  intro a ha u v
  rw [D.row_iff (fun j => (ha j).trans sub)]
  have entry (b : Fin n → Fin k) :
      D.p.grade (mask (e ∘ b)) = p.grade (mask b) ∧
      D.p.row (mask (e ∘ b)) (e (b 0)) = p.row (mask b) (b 0) := by
    rw [← e.grade,← e.row,mask,mask,map_eq_image,image_image]
    exact ⟨rfl,rfl⟩
  constructor
  · rintro ⟨b,hb,hu,hv⟩
    have all (j) : b j ∈ univ.map e.toEmbedding := by
      apply (D.part _).mp e.image_part
      rw [← hb]
      apply (ha j).trans
      rw [← cover,map_eq_image,image_biUnion]
      exact Subset.refl _
    choose c _ hc using fun j => mem_map.mp (all j)
    obtain rfl : b = e ∘ c := funext fun j => (hc j).symm
    refine ⟨c,hb,?_,?_⟩
    · rw [← (entry c).1]; exact hu
    · rw [← (entry c).2]; exact hv
  · rintro ⟨b,hb,hu,hv⟩
    refine ⟨e ∘ b,hb,?_,?_⟩
    · rw [(entry b).1]; exact hu
    · rw [Function.comp_apply,(entry b).2]; exact hv

/-- Match vertices exactly on the supports, with the edge correspondence fixed. -/
structure Carries (s : Fin k → Finset M) (t : Fin k → Finset N)
    (f : ↥U ≃ ↥V) : Prop where
  inc : ∀ i, ∀ x : U, x.val ∈ s i ↔ (f x).val ∈ t i

theorem vertices (a : Realized A n p s U) (b : Realized B n p t V) :
    ∃ f : ↥U ≃ ↥V, Carries s t f := by
  obtain ⟨f,h⟩ := a.support.unique b.support a.cover b.cover
  exact ⟨f,⟨h⟩⟩

variable {f : ↥U ≃ ↥V}

omit [lang.Structure M] [lang.Structure N] in
theorem Carries.list {m : ℕ} (h : Carries s t f) (i : Fin k)
    (x : Fin m → M) (y : Fin m → N)
    (xy : ∀ j, ∃ a : U, a.val = x j ∧ (f a).val = y j)
    (su : s i ⊆ U) (tv : t i ⊆ V) :
    univ.image x = s i ↔ univ.image y = t i := by
  have hit (a : U) : a.val ∈ univ.image x ↔ (f a).val ∈ univ.image y := by
    simp only [mem_image,mem_univ,true_and]
    apply exists_congr
    intro j
    obtain ⟨b,bx,by'⟩ := xy j
    rw [← bx,← by',Subtype.ext_iff.symm,Subtype.ext_iff.symm,f.injective.eq_iff]
  constructor
  · intro eq
    ext v
    by_cases hv : v ∈ V
    · obtain ⟨a,ha⟩ := f.surjective ⟨v,hv⟩
      have q := (hit a).symm.trans (show a.val ∈ univ.image x ↔ (f a).val ∈ t i by rw [eq]; exact h.inc i a)
      rw [ha] at q; exact q
    · refine iff_of_false (fun hy => ?_) (fun ht => hv (tv ht))
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      obtain ⟨a,_,e⟩ := xy j
      exact hv (e ▸ (f a).property)
  · intro eq
    ext v
    by_cases hv : v ∈ U
    · exact (hit ⟨v,hv⟩).trans (by rw [eq]; exact (h.inc i _).symm)
    · refine iff_of_false (fun hx => ?_) (fun hs => hv (su hs))
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      obtain ⟨a,e,_⟩ := xy j
      exact hv (e ▸ a.property)


theorem Realized.sub (a : Realized A n p s U) (i) : s i ⊆ U := by
  rw [← a.cover]
  exact subset_biUnion_of_mem s (mem_univ i)

theorem Realized.weight (a : Realized A n p s U) (x y : U) (u : M) :
    Weight (n-1) x.val y.val u ↔ x ≠ y ∧ u = A.order.value 0 := by
  constructor
  · intro h
    exact ⟨fun e => (A.weights.typed _ _ _ _ h).2.2.1 (congrArg Subtype.val e),
      (A.order.threshold_iff _ _).mp (a.light _ x.property _ y.property _ h)⟩
  · rintro ⟨ne,rfl⟩
    exact (A.weights.light_iff_pairs A.order a.vertices).mp a.light _ x.property _ y.property
      (fun e => ne (Subtype.ext e))

theorem weight_iff (a : Realized A n p s U) (b : Realized B n p t V)
    (f : ↥U ≃ ↥V) (x y : U) {u : M} {v : N}
    (h : v = B.order.value 0 ↔ u = A.order.value 0) :
    Weight (n-1) (f x).val (f y).val v ↔ Weight (n-1) x.val y.val u := by
  rw [a.weight,b.weight,h,Ne,Ne,f.injective.eq_iff]

/-- The arguments may repeat edges and need not list vertices in any preferred order. -/
theorem Carries.row (h : Carries s t f) (a : Realized A n p s U) (b : Realized B n p t V)
    {x : Fin n → Fin (width n) → M} {y : Fin n → Fin (width n) → N}
    (xy : ∀ i j, ∃ z : U, z.val = x i j ∧ (f z).val = y i j)
    {u v : M} {u' v' : N} (hu : ∀ r, u' = B.order.value r ↔ u = A.order.value r)
    (hv : ∀ r, v' = B.order.value r ↔ v = A.order.value r) :
    Row n y u' v' ↔ Row n x u v := by
  have su (i) : univ.image (x i) ⊆ U := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    obtain ⟨w,e,_⟩ := xy i j
    exact e ▸ w.property
  have tv (i) : univ.image (y i) ⊆ V := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    obtain ⟨w,_,e⟩ := xy i j
    exact e ▸ (f w).property
  rw [a.read _ su,b.read _ tv]
  apply exists_congr
  intro c
  exact and_congr (forall_congr' fun i =>
    (h.list _ _ _ (xy i) (a.sub _) (b.sub _)).symm) (and_congr (hu _) (hv _))

/-- Any specific isomorphism of decoded S3 tables induces a vertex bijection.
Unused ambient vertices are excluded from the two carriers. -/
theorem decoded {W : Finset M} {Z : Finset N}
    (D : DecodedBlock A.toLocalLaws n W) (E : DecodedBlock B.toLocalLaws n Z)
    (i : UnsignedCode.Embedding D.p E.p) (onto : Function.Surjective i)
    (cu : univ.biUnion D.actual = U) (cv : univ.biUnion E.actual = V)
    (vu : ∀ x ∈ U, Vertex (n-1) x) (vv : ∀ x ∈ V, Vertex (n-1) x)
    (lu : LightSet (n-1) (U : Set M)) (lv : LightSet (n-1) (V : Set N)) :
    Realized A n D.p D.actual U ∧ Realized B n D.p (E.actual ∘ i) V ∧
      ∃ f : ↥U ≃ ↥V, Carries D.actual (E.actual ∘ i) f := by
  have eq : univ.biUnion (E.actual ∘ i) = V := by
    have all : univ.image i = univ := by
      ext x
      simpa using onto x
    rw [← cv,← all,image_biUnion]
    rfl
  have a := of_decoded (A := A) (s := D.actual) D (UnsignedCode.Embedding.refl D.p D.admissible.laws.whole)
    (fun _ => rfl) cu vu lu
  have b := of_decoded (A := B) (s := E.actual ∘ i) E i (fun _ => rfl) eq vv lv
  exact ⟨a,b,vertices a b⟩

end Survival.StableMatch

end VCSimpler.FO.Auxiliary
