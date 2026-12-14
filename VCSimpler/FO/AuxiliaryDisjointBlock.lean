module

public import VCSimpler.FO.AuxiliaryTheory
public import VCSimpler.FO.UnsignedAtlas

/-! # Realizing an admitted block on its vertex union

The factorial construction gives padded supports. Remove the unused places
and restrict to an arbitrary list of distinct vertices. The table on this
list is the table of the trace subblock, even if the list sees no edges.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.DisjointBlock

open Finset UnsignedCode
open TableCode (mask)

variable {n k m l : ℕ} {p : Data (Fin k)} {V W : Type} [DecidableEq V] [DecidableEq W]

/-- S3 on supports, allowing unused vertices in the ambient type. -/
structure Presentation (n : ℕ) (p : Data (Fin k)) (s : Fin k → Finset V) : Prop where
  bound : k ≤ n
  admissible : Admissible p
  inj : Function.Injective s
  card : ∀ i, (s i).card = width n
  part : ∀ B, p.part B ↔ ∀ i, s i ⊆ B.biUnion s → i ∈ B
  size : ∀ B, p.part B → (B.biUnion s).card =
    Nat.factorial (n+1) - Nat.factorial (n+1-B.card)

namespace Presentation

variable {s : Fin k → Finset V} (h : Presentation n p s)
include h

theorem trace_iff (B) : p.part B ↔ ∃ U, Supports.trace s univ U = B := by
  rw [h.part]
  constructor
  · intro c
    refine ⟨B.biUnion s,?_⟩
    ext i
    exact ⟨fun t => c i (Finset.mem_filter.mp t).2,
      fun t => mem_filter.mpr ⟨mem_univ _,subset_biUnion_of_mem s t⟩⟩
  · rintro ⟨U,rfl⟩ i sub
    exact mem_filter.mpr ⟨mem_univ _,sub.trans
      (biUnion_subset.mpr fun _ t => (mem_filter.mp t).2)⟩

theorem restrict {q : Data (Fin l)} (e : Embedding q p) :
    Presentation n q (s ∘ e) := by
  refine ⟨e.le.trans h.bound,h.admissible.of_embedding e,h.inj.comp e.toEmbedding.injective,
    fun i => h.card _,?_,?_⟩
  · intro B
    rw [e.part,h.part,map_eq_image,image_biUnion]
    constructor
    · intro c i sub
      obtain ⟨j,hj,eq⟩ := mem_image.mp (c (e i) sub)
      exact e.toEmbedding.injective eq ▸ hj
    · intro c i sub
      have hi := (h.part _).mp e.image_part i (sub.trans
        (biUnion_subset.mpr fun j _ => subset_biUnion_of_mem s
          (mem_map.mpr ⟨j,mem_univ _,rfl⟩)))
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact mem_image.mpr ⟨j,c j sub,rfl⟩
  · intro B hb
    have size := h.size _ ((e.part B).mp hb)
    rw [card_map,map_eq_image,image_biUnion] at size
    exact size

theorem pull {x : W → V} (inj : Function.Injective x) {t : Fin k → Finset W}
    (eq : ∀ i, (t i).image x = s i) : Presentation n p t := by
  obtain rfl : s = fun i => (t i).image x := funext fun i => (eq i).symm
  refine ⟨h.bound,h.admissible,fun i j e => h.inj (by rw [e]),?_,?_,?_⟩
  · intro i
    simpa only [card_image_of_injective _ inj] using h.card i
  · intro B
    simpa only [← biUnion_image,image_subset_image_iff inj] using h.part B
  · intro B hb
    simpa only [← biUnion_image,card_image_of_injective _ inj] using h.size B hb

theorem push {x : V → W} (inj : Function.Injective x) :
    Presentation n p (fun i => (s i).image x) := by
  refine ⟨h.bound,h.admissible,(image_injective inj).comp h.inj,?_,?_,?_⟩
  · intro i
    rw [card_image_of_injective _ inj,h.card]
  · intro B
    simp only [← biUnion_image,image_subset_image_iff inj,h.part]
  · intro B hb
    rw [← biUnion_image,card_image_of_injective _ inj,h.size B hb]

theorem coordinates {x : Fin m → V} (inj : Function.Injective x)
    (all : ∀ i, s i ⊆ univ.image x) :
    ∃ t : Fin k → Finset (Fin m), Presentation n p t ∧ ∀ i, (t i).image x = s i := by
  let t := fun i => univ.filter fun j => x j ∈ s i
  have eq (i) : (t i).image x = s i := by
    ext v
    constructor
    · intro hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hj).2
    · intro hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (all i hv)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hv⟩,rfl⟩
  exact ⟨t,h.pull inj eq,eq⟩

/-- Read the table on any injective list of vertices, with the grade and
the distinguished first entry calculated in the original block. -/
theorem permitted [NeZero n] {x : Fin m → V} (inj : Function.Injective x)
    {q : Table n m} (read : ∀ a i j, q a i j ↔ ∃ b : Fin n → Fin k,
      (∀ r, univ.image (x ∘ a r) = s (b r)) ∧
        i.val = p.grade (mask b) ∧ j.val = p.row (mask b) (b 0)) :
    Permitted admitted q := by
  let B := Supports.trace s univ (univ.image x)
  have part : p.part B := (h.trace_iff _).mpr ⟨_,rfl⟩
  let e := Embedding.ofPart part
  have mem (i) : e i ∈ B := by
    have hi : e i ∈ e.range := mem_map.mpr ⟨i,mem_univ _,rfl⟩
    rwa [show e.range = B from Embedding.range_ofPart part] at hi
  obtain ⟨t,ht,eq⟩ := (h.restrict e).coordinates inj (fun i => (mem_filter.mp (mem i)).2)
  refine ⟨_,ht.bound,_,ht.admissible,t,ht.inj,ht.card,ht.trace_iff,ht.size,?_⟩
  intro a i j
  rw [read]
  have same (r) (l : Fin B.card) : univ.image (a r) = t l ↔ univ.image (x ∘ a r) = s (e l) := by
    rw [← image_image,← show (t l).image x = s (e l) from eq l,(image_injective inj).eq_iff]
  have entry (b : Fin n → Fin B.card) :
      (i.val = (p.onPart B).grade (mask b) ∧ j.val = (p.onPart B).row (mask b) (b 0)) ↔
        (i.val = p.grade (mask (e ∘ b)) ∧ j.val = p.row (mask (e ∘ b)) (e (b 0))) := by
    rw [← e.grade,← e.row,mask,mask,map_eq_image,image_image]
  constructor
  · rintro ⟨b,hb,v⟩
    have inside (r) : b r ∈ e.range := by
      rw [show e.range = B from Embedding.range_ofPart part]
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [← hb,← image_image]
      exact image_subset_image (subset_univ _)
    choose c _ hc using fun r => mem_map.mp (inside r)
    obtain rfl : b = e ∘ c := funext fun r => (hc r).symm
    exact ⟨c,fun r => (same _ _).mpr (hb r),(entry c).mpr v⟩
  · rintro ⟨b,hb,v⟩
    exact ⟨e ∘ b,fun r => (same _ _).mp (hb r),(entry b).mp v⟩

end Presentation

/-- A concrete finite carrier with no padding. -/
structure Copy (n : ℕ) (p : Data (Fin k)) where
  m : ℕ
  s : Fin k → Finset (Fin m)
  valid : Presentation n p s
  cover : univ.biUnion s = univ

theorem exists_copy (hp : Admissible p) (bound : k ≤ n) : Nonempty (Copy n p) := by
  classical
  let P := univ.filter p.part
  have mem (B) : B ∈ P ↔ p.part B := by simp [P]
  obtain ⟨s,W,b⟩ := Supports.Block.realize (F := univ) (P := P) (n := n)
    (by simpa using bound) ((mem _).mpr hp.laws.whole) ((mem _).mpr hp.laws.empty)
    (fun i _ => (mem _).mpr (hp.laws.single i)) (fun _ _ => subset_univ _)
    (fun _ a _ c => (mem _).mpr (hp.laws.inter ((mem _).mp a) ((mem _).mp c))) .factorial
  have h : Presentation n p s := by
    refine ⟨bound,hp,fun i j e => b.support_injective (mem_univ i) (mem_univ j) e.le,
      fun i => b.card_support (mem_univ i),?_,fun B hb => b.card_union ((mem B).mpr hb)⟩
    intro B
    rw [← mem]
    constructor
    · intro hb i sub
      exact b.closure_le hb (Subset.refl B) (mem_filter.mpr ⟨mem_univ i,sub⟩)
    · intro closed
      have eq : Supports.trace s univ (B.biUnion s) = B := by
        ext i
        exact ⟨fun hi => closed i (mem_filter.mp hi).2,fun hi =>
          mem_filter.mpr ⟨mem_univ _,subset_biUnion_of_mem s hi⟩⟩
      exact eq ▸ b.trace_part _
  let U := univ.biUnion s
  let x := fun i : Fin U.card => (U.equivFin.symm i).val
  have inj : Function.Injective x := Subtype.val_injective.comp U.equivFin.symm.injective
  have eq : univ.image x = U := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact (U.equivFin.symm i).property
    · intro hv
      exact mem_image.mpr ⟨U.equivFin ⟨v,hv⟩,mem_univ _,by simp [x]⟩
  obtain ⟨t,ht,et⟩ := h.coordinates inj (fun i => eq.symm ▸ subset_biUnion_of_mem s (mem_univ i))
  refine ⟨⟨_,t,ht, image_injective inj ?_⟩⟩
  rw [biUnion_image,eq]
  simp only [et,U]

end VCSimpler.FO.Auxiliary.DisjointBlock
