module

public import VCSimpler.FO.AuxiliaryDisjointRealization

/-! # Transferring all supported edges of a decoded block -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PathStep

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset UnsignedCode
open TableCode (mask)

variable {M : Type} [lang.Structure M] [DecidableEq M] {n k m : ℕ} [NeZero n]
  {l : Auxiliary.Laws M} {p : Data (Fin k)}

/-- A presentation on its actual supports. No choice of numbering is
required on passage to a subblock, including the empty subblock. -/
structure Block (l : Auxiliary.Laws M) (n : ℕ) [NeZero n] (p : Data (Fin k)) where
  edge : Fin k → Finset M
  valid : DisjointBlock.Presentation n p edge
  complete : ∀ a, univ.image a ⊆ univ.biUnion edge →
    (MapClause.EdgeAt n a (l.order.value 1) ↔ ∃ i, univ.image a = edge i)
  read : ∀ (b : Fin n → Fin k) (a : Family n (width n) M),
    (∀ r, univ.image (a r) = edge (b r)) → ∀ u v,
      Row n a u v ↔ u = l.order.value (p.grade (mask b)) ∧
        v = l.order.value (p.row (mask b) (b 0))

namespace Block

def ofDecoded {U : Finset M} (l : Auxiliary.Laws M) (D : DecodedBlock l.toLocalLaws n U) :
    Block l n D.p where
  edge i := (D.edge i).val
  valid := ⟨D.bound,D.admissible,Subtype.val_injective.comp D.edge.injective,
    fun i => edge_width _ (D.edge i).property,D.part,D.size⟩
  complete := by
    intro a ha
    exact D.edge_iff a (ha.trans (biUnion_subset.mpr fun i _ =>
      ((mem_edgesOn _).mp (D.edge i).property).1))
  read := D.read

def ofIsolated {S : Set M} {d : M} {s : Fin k → Finset M}
    (h : DisjointBlock.Isolated l n S d p s) : Block l n p :=
  ⟨s,h.valid,h.edge_iff,h.read_indices⟩

variable (D : Block l n p) (E : Block l (n+1) p)

theorem listing (i : Fin k) : ∃ a : Fin (width n) → M, univ.image a = D.edge i := by
  let f := (D.edge i).equivFin.trans (finCongr (D.valid.card i))
  refine ⟨Subtype.val ∘ f.symm, ?_⟩
  ext x
  rw [mem_image]
  exact ⟨fun ⟨j,_,e⟩ => e ▸ (f.symm j).property,fun hx =>
    ⟨f ⟨x,hx⟩,mem_univ _,by simp⟩⟩

theorem edgeAt {a : Fin (width n) → M} {i : Fin k} (e : univ.image a = D.edge i) :
    MapClause.EdgeAt n a (l.order.value 1) :=
  (D.complete a (e.le.trans (subset_biUnion_of_mem _ (mem_univ i)))).mpr ⟨i,e⟩

theorem vertices (x : M) (hx : x ∈ univ.biUnion D.edge) : Vertex (n-1) x := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨a,ha⟩ := D.listing i
  rw [← ha] at hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact (l.typing n (fun _ => a) _ _ (D.edgeAt ha)).vertex 0 j

/-- Membership in the vertex union of a list is determined by its mask. -/
theorem support {r : ℕ} {b : Fin r → Fin k} {a : Family r (width n) M}
    (ha : ∀ j, univ.image (a j) = D.edge (b j)) :
    Set.range (Function.uncurry a) = ↑((mask b).biUnion D.edge) := by
  ext x
  simp only [mem_coe,mem_biUnion,mask,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,by rw [← ha]; exact mem_image_of_mem _ (mem_univ j)⟩
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    rw [← ha] at h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact ⟨(i,j),rfl⟩

/-- The closure of a family of edges is the same in both presentations,
since it is the least part containing the family. -/
theorem span {r : ℕ} [NeZero r] (F : Block l r p) (B : Finset (Fin k)) (i : Fin k)
    (sub : D.edge i ⊆ B.biUnion D.edge) : F.edge i ⊆ B.biUnion F.edge := by
  let C := univ.filter fun j => F.edge j ⊆ B.biUnion F.edge
  have le : B ⊆ C := fun j hj => mem_filter.mpr ⟨mem_univ _,subset_biUnion_of_mem _ hj⟩
  have part : p.part C := (F.valid.part _).mpr fun j sj =>
    mem_filter.mpr ⟨mem_univ _,sj.trans (biUnion_subset.mpr fun _ h => (mem_filter.mp h).2)⟩
  exact (mem_filter.mp ((D.valid.part _).mp part i
    (sub.trans (biUnion_subset.mpr fun _ h => subset_biUnion_of_mem _ (le h))))).2

theorem select {r : ℕ} {b : Fin r → Fin k} {a : Family r (width n) M}
    (ha : ∀ j, univ.image (a j) = D.edge (b j)) (f : Pick r (width n))
    (hf : MapClause.EdgeAt n (Family.select a f) (l.order.value 1)) :
    ∃ i, univ.image (Family.select a f) = D.edge i ∧ D.edge i ⊆ (mask b).biUnion D.edge := by
  have sub : univ.image (Family.select a f) ⊆ (mask b).biUnion D.edge := by
    rw [Survival.sub_image,← D.support ha]
    exact (Family.supported_iff a _).mpr ⟨f,rfl⟩
  obtain ⟨i,hi⟩ := (D.complete _ (sub.trans (biUnion_subset.mpr fun j _ =>
    subset_biUnion_of_mem _ (mem_univ j)))).mp hf
  exact ⟨i,hi,hi ▸ sub⟩

theorem pick {r : ℕ} {b : Fin r → Fin k} {a : Family r (width n) M}
    (ha : ∀ j, univ.image (a j) = D.edge (b j)) {i : Fin k}
    (hi : D.edge i ⊆ (mask b).biUnion D.edge) :
    ∃ f, univ.image (Family.select a f) = D.edge i := by
  obtain ⟨x,hx⟩ := D.listing i
  have sub : Family.supported a x := by
    unfold Family.supported
    rw [D.support ha,← Survival.sub_image,hx]
    exact hi
  obtain ⟨f,rfl⟩ := (Family.supported_iff _ _).mp sub
  exact ⟨f,hx⟩

theorem rows {b : Fin n → Fin k} {a : Family n (width n) M}
    {y : Family n (width (n+1)) M} (ha : ∀ j, univ.image (a j) = D.edge (b j))
    (hy : ∀ j, univ.image (y j) = E.edge (b j)) (u v : M) :
    Row n a u v ↔ Row (n+1) (Family.pad y) u v := by
  let c : Fin (n+1) → Fin k := fun i => b (Fin.cases 0 id i)
  have eq : mask c = mask b := by
    ext x
    simp only [mask,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨i,h⟩ => ⟨_,show b (Fin.cases 0 id i) = x from h⟩,
      fun ⟨i,h⟩ => ⟨i.succ,by simpa [c] using h⟩⟩
  rw [D.read b a ha,E.read c (Family.pad y) (fun i => hy (Fin.cases (motive := fun _ => Fin n) 0 id i)),eq]
  rfl

end Block

end VCSimpler.FO.Auxiliary.PathStep
