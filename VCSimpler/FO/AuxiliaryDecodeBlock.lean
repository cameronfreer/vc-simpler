module

public import VCSimpler.FO.AuxiliarySupport
public import VCSimpler.FO.AuxiliaryBlockMaps

/-! # Recovering the admitted block on a light vertex set

Decode a permitted table on the support of the edges. Its abstract points
are identified with the actual finite vertex sets. The row description
allows repeated edges and arbitrary orderings of each edge.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language Finset UnsignedCode
open TableCode (mask)

variable {M : Type} [lang.Structure M] [DecidableEq M] {n k : ℕ} [NeZero n]
  {l : LocalLaws M} {U : Finset M}

/-- S3 data indexed by the actual edges via an equivalence. -/
structure DecodedBlock (l : LocalLaws M) (n : ℕ) [NeZero n] (U : Finset M) where
  k : ℕ
  bound : k ≤ n
  p : Data (Fin k)
  admissible : Admissible p
  edge : Fin k ≃ ↥(edgesOn l n U)
  part : ∀ A, p.part A ↔
    ∀ i, (edge i).val ⊆ A.biUnion (fun j => (edge j).val) → i ∈ A
  size : ∀ A, p.part A → (A.biUnion fun j => (edge j).val).card =
    Nat.factorial (n+1) - Nat.factorial (n+1-A.card)
  read : ∀ (b : Fin n → Fin k) (a : Fin n → Fin (width n) → M),
    (∀ r, univ.image (a r) = (edge (b r)).val) → ∀ u v,
      Row n a u v ↔ u = l.order.value (p.grade (mask b)) ∧
        v = l.order.value (p.row (mask b) (b 0))

namespace DecodedBlock

omit [lang.Structure M] in
private theorem enumerate {A : Finset M} (ha : A.card = k) :
    ∃ a : Fin k → M, univ.image a = A := by
  subst k
  refine ⟨index A, ?_⟩
  ext x
  constructor
  · rintro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (A.equivFin.symm i).property
  · intro hx
    exact mem_image.mpr ⟨A.equivFin ⟨x,hx⟩,mem_univ _,by simp [index]⟩

omit [lang.Structure M] [DecidableEq M] in
private theorem index_inj (W : Finset M) : Function.Injective (index W) :=
  Subtype.val_injective.comp W.equivFin.symm.injective

omit [lang.Structure M] in
private theorem factor {W : Finset M} {a : Fin k → M} (h : univ.image a ⊆ W) :
    ∃ b : Fin k → Fin W.card, index W ∘ b = a := by
  refine ⟨fun i => W.equivFin ⟨a i,h (mem_image_of_mem a (mem_univ i))⟩,?_⟩
  funext i
  simp [index]

omit [lang.Structure M] in
private theorem closed_iff {W : Finset M} (s : Fin k → Finset (Fin W.card))
    (A : Finset (Fin k)) :
    (∃ T, Supports.trace s univ T = A) ↔
      ∀ i, (s i).image (index W) ⊆ A.biUnion (fun j => (s j).image (index W)) → i ∈ A := by
  simp only [← biUnion_image, image_subset_image_iff (index_inj W)]
  constructor
  · rintro ⟨T,rfl⟩ i sub
    have u : (Supports.trace s univ T).biUnion s ⊆ T :=
      biUnion_subset.mpr fun _ j => (mem_filter.mp j).2
    exact mem_filter.mpr ⟨mem_univ _,sub.trans u⟩
  · intro h
    refine ⟨A.biUnion s,?_⟩
    ext i
    exact ⟨fun a => h i (mem_filter.mp a).2,
      fun a => mem_filter.mpr ⟨mem_univ _,subset_biUnion_of_mem s a⟩⟩

/-- Internal table coordinates before passing to vertex sets in M. -/
private structure Coordinates (l : LocalLaws M) (n : ℕ) [NeZero n] (W : Finset M)
    (p : Data (Fin k)) (s : Fin k → Finset (Fin W.card)) : Prop where
  inj : Function.Injective s
  width_eq : ∀ i, (s i).card = width n
  read : ∀ a i j, readTable (index W) (thresholds l n) a i j ↔
    ∃ b : Fin n → Fin k, (∀ r, univ.image (a r) = s (b r)) ∧
      i.val = p.grade (mask b) ∧ j.val = p.row (mask b) (b 0)

variable {W : Finset M} {p : Data (Fin k)} {s : Fin k → Finset (Fin W.card)}

private theorem Coordinates.mem (C : Coordinates l n W p s) (i : Fin k) :
    (s i).image (index W) ∈ edgesOn l n W := by
  obtain ⟨a,ha⟩ := enumerate (C.width_eq i)
  have diag := (C.read (fun _ => a) (first n) (first n)).mpr
    ⟨fun _ => i,fun _ => ha,(diagonal p id (n := n) i 1 1).mpr ⟨rfl,rfl⟩⟩
  refine (mem_edgesOn l).mpr ⟨image_subset_iff.mpr (fun j _ => (W.equivFin.symm j).property),
    index W ∘ a,diag,?_⟩
  rw [← ha, image_image]

private theorem Coordinates.onto (C : Coordinates l n W p s)
    {A : Finset M} (h : A ∈ edgesOn l n W) :
    ∃ i, (s i).image (index W) = A := by
  obtain ⟨sub,a,edge,rfl⟩ := (mem_edgesOn l).mp h
  obtain ⟨b,hb⟩ := factor sub
  have t : readTable (index W) (thresholds l n) (fun _ => b) (first n) (first n) := by
    simp only [readTable,hb]
    exact edge
  obtain ⟨c,hc,_⟩ := (C.read _ _ _).mp t
  exact ⟨c 0, by rw [← hc 0, image_image, hb]⟩

private theorem Coordinates.equiv (C : Coordinates l n W p s)
    (eq : edgesOn l n W = edgesOn l n U) :
    ∃ e : Fin k ≃ ↥(edgesOn l n U), ∀ i, (e i).val = (s i).image (index W) := by
  let f : Fin k → ↥(edgesOn l n U) := fun i => ⟨_,eq ▸ C.mem i⟩
  have inj : Function.Injective f := fun i j h =>
    C.inj (image_injective (index_inj W) (congrArg Subtype.val h))
  have onto : Function.Surjective f := by
    intro A
    obtain ⟨i,hi⟩ := C.onto (A := A.val) (by rw [eq]; exact A.property)
    exact ⟨i,Subtype.ext hi⟩
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩, fun _ => rfl⟩

private theorem Coordinates.row (C : Coordinates l n W p s)
    (b : Fin n → Fin k) (a : Fin n → Fin (width n) → M)
    (ha : ∀ r, univ.image (a r) = (s (b r)).image (index W)) (u v : M) :
    Row n a u v ↔ u = l.order.value (p.grade (mask b)) ∧
      v = l.order.value (p.row (mask b) (b 0)) := by
  have sub (r) : univ.image (a r) ⊆ W := by
    rw [ha]
    exact ((mem_edgesOn l).mp (C.mem _)).1
  choose f hf using fun r => factor (sub r)
  have hs (r) : univ.image (f r) = s (b r) := by
    apply image_injective (index_inj W)
    rw [image_image,hf,ha]
  have read (i j : Fin (n+1)) :
      Row n a (l.order.value i.val) (l.order.value j.val) ↔
        i.val = p.grade (mask b) ∧ j.val = p.row (mask b) (b 0) := by
    have e := C.read f i j
    simp only [readTable, hf, thresholds] at e
    rw [e]
    refine ⟨?_, fun t => ⟨b,hs,t⟩⟩
    rintro ⟨c,hc,t⟩
    have eq : c = b := funext fun r => C.inj ((hc r).symm.trans (hs r))
    rwa [eq] at t
  constructor
  · intro r
    have typed := l.typing _ _ _ _ r
    obtain ⟨i,_,hi,hu⟩ := typed.grade
    obtain ⟨j,_,hj,hv⟩ := typed.entry
    rw [(l.order.threshold_iff _ _).mp hu,(l.order.threshold_iff _ _).mp hv] at r ⊢
    obtain ⟨gi,ej⟩ := (read ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩).mp r
    exact ⟨congrArg l.order.value gi,congrArg l.order.value ej⟩
  · rintro ⟨rfl,rfl⟩
    have gb : p.grade (mask b) ≤ n :=
      (p.bound _).trans (card_image_le.trans (by simp))
    have rb := (p.le (mem_image_of_mem b (mem_univ (0 : Fin n)))).trans gb
    exact (read ⟨_,Nat.lt_succ_of_le gb⟩ ⟨_,Nat.lt_succ_of_le rb⟩).mpr ⟨rfl,rfl⟩

/-- Decode on the edge union, so the original vertex set may be arbitrarily
large and may contain isolated vertices. -/
theorem exists_of_light (l : LocalLaws M) (U : Finset M)
    (vert : ∀ x ∈ U, Vertex (n-1) x) (light : LightSet (n-1) (U : Set M)) :
    Nonempty (DecodedBlock l n U) := by
  let W := (edgesOn l n U).biUnion id
  obtain ⟨_,eq,k,hk,p,ad,s,inj,w,part,size,read⟩ := supported_table l U vert light
  have C : Coordinates l n W p s := ⟨inj,w,read⟩
  obtain ⟨e,he⟩ := C.equiv eq
  refine ⟨⟨k,hk,p,ad,e,?_,?_,?_⟩⟩
  · intro A
    simp only [he]
    exact (part A).trans (closed_iff s A)
  · intro A hA
    simp only [he,← biUnion_image,card_image_of_injective _ (index_inj W)]
    exact size A hA
  · intro b a ha
    simp only [he] at ha
    exact C.row b a ha

end DecodedBlock

/-- A choice of admitted data with the actual edges as its points. -/
noncomputable def decodeBlock (l : LocalLaws M) (n : ℕ) [NeZero n] (U : Finset M)
    (vert : ∀ x ∈ U, Vertex (n-1) x) (light : LightSet (n-1) (U : Set M)) :
    DecodedBlock l n U :=
  Classical.choice (DecodedBlock.exists_of_light l U vert light)

namespace DecodedBlock

variable (D : DecodedBlock l n U)

theorem card : D.k = (edgesOn l n U).card := by
  simpa using Fintype.card_congr D.edge

/-- Closed families expressed as sets of actual edges. -/
def Closed (F : Set ↥(edgesOn l n U)) : Prop :=
  ∀ A : ↥(edgesOn l n U), (A.val : Set M) ⊆ ⋃ B ∈ F, (B.val : Set M) → A ∈ F

theorem part_iff_closed (A : Finset (Fin D.k)) :
    D.p.part A ↔ Closed (D.edge '' (A : Set (Fin D.k))) := by
  have union_eq :
      (↑(A.biUnion fun i => (D.edge i).val) : Set M) =
        ⋃ B ∈ D.edge '' (A : Set (Fin D.k)), (B.val : Set M) := by
    ext x
    simp only [mem_coe,mem_biUnion,Set.mem_iUnion,Set.mem_image]
    constructor
    · rintro ⟨i,hi,hx⟩
      exact ⟨D.edge i,⟨i,hi,rfl⟩,hx⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,hx⟩
      exact ⟨i,hi,hx⟩
  have mem (i) : D.edge i ∈ D.edge '' (A : Set (Fin D.k)) ↔ i ∈ A :=
    D.edge.injective.mem_set_image
  rw [D.part]
  constructor
  · intro a B sub
    obtain ⟨i,rfl⟩ := D.edge.surjective B
    rw [← union_eq] at sub
    exact (mem i).mpr (a i sub)
  · intro a i sub
    apply (mem i).mp
    apply a
    rw [← union_eq]
    exact sub

/-- An arbitrary family of actual edges can be tested without first
choosing a numbering of that family. -/
theorem part_actual (F : Finset ↥(edgesOn l n U)) :
    D.p.part (F.image D.edge.symm) ↔
      ∀ A : ↥(edgesOn l n U), A.val ⊆ F.biUnion Subtype.val → A ∈ F := by
  rw [D.part, image_biUnion]
  simp only [Equiv.apply_symm_apply]
  have mem (i) : i ∈ F.image D.edge.symm ↔ D.edge i ∈ F := by
    constructor
    · intro h
      obtain ⟨A,hA,rfl⟩ := mem_image.mp h
      simpa
    · intro h
      exact mem_image.mpr ⟨D.edge i,h,D.edge.symm_apply_apply i⟩
  simp only [mem]
  constructor
  · intro h A
    obtain ⟨i,rfl⟩ := D.edge.surjective A
    exact h i
  · exact fun h i => h (D.edge i)

/-- The diagonal test is independent of the ordering of the vertices. -/
theorem edgeAt (i : Fin D.k) {a : Fin (width n) → M}
    (ha : univ.image a = (D.edge i).val) : MapClause.EdgeAt n a (l.order.value 1) := by
  apply (D.read (fun _ => i) (fun _ => a) (fun _ => ha) _ _).mpr
  exact (diagonal D.p l.order.value (n := n) i _ _).mpr ⟨rfl,rfl⟩

/-- All listed sets are edges exactly when there are outputs. The only
ambient condition is that the vertices in the lists belong to U. -/
theorem row_iff {a : Fin n → Fin (width n) → M} (sub : ∀ r, univ.image (a r) ⊆ U)
    (u v : M) :
    Row n a u v ↔ ∃ b : Fin n → Fin D.k,
      (∀ r, univ.image (a r) = (D.edge (b r)).val) ∧
      u = l.order.value (D.p.grade (mask b)) ∧
      v = l.order.value (D.p.row (mask b) (b 0)) := by
  constructor
  · intro pos
    let E (i : Fin n) : ↥(edgesOn l n U) :=
      ⟨univ.image (a i),(mem_edgesOn l).mpr ⟨sub i,a i,(l.listed_edges pos i).2,rfl⟩⟩
    let b := D.edge.symm ∘ E
    have hb (i) : univ.image (a i) = (D.edge (b i)).val := by
      rw [show b i = D.edge.symm (E i) from rfl,Equiv.apply_symm_apply]
    exact ⟨b,hb,(D.read b a hb u v).mp pos⟩
  · rintro ⟨b,hb,h⟩
    exact (D.read b a hb u v).mpr h

theorem read_actual (b : Fin n → ↥(edgesOn l n U)) (a : Fin n → Fin (width n) → M)
    (ha : ∀ i, univ.image (a i) = (b i).val) (u v : M) :
    Row n a u v ↔
      u = l.order.value (D.p.grade ((mask b).image D.edge.symm)) ∧
      v = l.order.value (D.p.row ((mask b).image D.edge.symm) (D.edge.symm (b 0))) := by
  have h (i) : univ.image (a i) = (D.edge ((D.edge.symm ∘ b) i)).val := by
    simp [ha]
  simpa only [mask, image_image, Function.comp_apply] using D.read _ a h u v

theorem listings {m : ℕ} (b : Fin m → Fin D.k) :
    ∃ a : Fin m → Fin (width n) → M, ∀ r, univ.image (a r) = (D.edge (b r)).val := by
  choose a ha using fun i => enumerate (edge_width l (D.edge (b i)).property)
  exact ⟨a,ha⟩

/-- Every entry on a nonempty mask is readable. Pad the mask with
repetitions and put the requested edge first. -/
theorem recover {A : Finset (Fin D.k)} {x : Fin D.k} (hx : x ∈ A) :
    ∃ (b : Fin n → Fin D.k) (a : Fin n → Fin (width n) → M),
      mask b = A ∧ b 0 = x ∧ (∀ i, univ.image (a i) = (D.edge (b i)).val) ∧
      ∀ u v, Row n a u v ↔
        u = l.order.value (D.p.grade A) ∧ v = l.order.value (D.p.row A x) := by
  have size : A.card ≤ n := (card_le_univ A).trans (by simpa using D.bound)
  obtain ⟨b,hb,hx'⟩ := TableCode.exists_list size hx
  obtain ⟨a,ha⟩ := D.listings b
  refine ⟨b,a,hb,hx',ha,?_⟩
  simpa only [hb,hx'] using D.read b a ha


/-- Reading at named thresholds recovers both natural numbers exactly. -/
theorem read_indices (b : Fin n → Fin D.k) (a : Fin n → Fin (width n) → M)
    (ha : ∀ r, univ.image (a r) = (D.edge (b r)).val) (i j : ℕ) :
    Row n a (l.order.value i) (l.order.value j) ↔
      i = D.p.grade (mask b) ∧ j = D.p.row (mask b) (b 0) := by
  rw [D.read b a ha,l.order.value_injective.eq_iff,l.order.value_injective.eq_iff]

/-- Reading a concrete edge with arbitrary vertex ordering agrees with
membership in the decoded block. -/
theorem edge_iff (a : Fin (width n) → M) (sub : univ.image a ⊆ U) :
    MapClause.EdgeAt n a (l.order.value 1) ↔ ∃ i, univ.image a = (D.edge i).val := by
  constructor
  · intro h
    let A : ↥(edgesOn l n U) := ⟨univ.image a,(mem_edgesOn l).mpr ⟨sub,a,h,rfl⟩⟩
    exact ⟨D.edge.symm A,congrArg Subtype.val (D.edge.apply_symm_apply A).symm⟩
  · rintro ⟨i,hi⟩
    exact D.edgeAt i hi

section Transport

variable {V : Finset M} (E : DecodedBlock l (n+1) V)
  (e : ↥(edgesOn l n U) ≃ ↥(edgesOn l (n+1) V))

/-- Reindex an actual edge correspondence on the two decoded blocks. -/
def reindex : Fin D.k ≃ Fin E.k := D.edge.trans (e.trans E.edge.symm)

theorem reindex_apply (i : Fin D.k) :
    E.edge (D.reindex E e i) = e (D.edge i) :=
  E.edge.apply_symm_apply _

theorem part_map (closed : ∀ F, Closed F ↔ Closed (e '' F)) (A : Finset (Fin D.k)) :
    D.p.part A ↔ E.p.part (A.map (D.reindex E e).toEmbedding) := by
  rw [D.part_iff_closed,E.part_iff_closed,closed,coe_map,Set.image_image,Set.image_image]
  have eq : (fun i => E.edge ((D.reindex E e).toEmbedding i)) = fun i => e (D.edge i) :=
    funext (D.reindex_apply E e)
  rw [eq]

private theorem pad_mask {m : ℕ} (b : Fin n → Fin k) (f : Fin k ↪ Fin m) :
    mask (fun i : Fin (n+1) => f (b (Fin.cases 0 id i))) = (mask b).map f := by
  rw [map_eq_image,mask,mask,image_image]
  ext x
  simp only [mem_image,mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.succ,by simp⟩

/-- The row comparison is in the form used by S4, with the first
target edge repeated at the new position. -/
def PreservesRows : Prop :=
  ∀ {x : Family n (width n) M} {y : Family n (width (n+1)) M}
    (a : Fin n → ↥(edgesOn l n U)),
    (∀ i, univ.image (x i) = (a i).val) →
    (∀ i, univ.image (y i) = (e (a i)).val) →
    ∀ u v, Row n x u v ↔ Row (n+1) (Family.pad y) u v

theorem entry_map (rows : PreservesRows e)
    {A : Finset (Fin D.k)} {i : Fin D.k} (hi : i ∈ A) :
    E.p.grade (A.map (D.reindex E e).toEmbedding) = D.p.grade A ∧
    E.p.row (A.map (D.reindex E e).toEmbedding) (D.reindex E e i) = D.p.row A i := by
  obtain ⟨b,x,rfl,rfl,hx,read⟩ := D.recover hi
  let f := D.reindex E e
  obtain ⟨y,hy⟩ := E.listings (f ∘ b)
  have ht (j) : univ.image (y j) = (e (D.edge (b j))).val := by
    rw [hy,Function.comp_apply]
    exact congrArg Subtype.val (D.reindex_apply E e _)
  let c : Fin (n+1) → Fin E.k := fun j => f (b (Fin.cases 0 id j))
  have hc (j) : univ.image (Family.pad y j) = (E.edge (c j)).val :=
    hy (Fin.cases (motive := fun _ => Fin n) 0 id j)
  have out := (rows (D.edge ∘ b) hx ht _ _).mp ((read _ _).mpr ⟨rfl,rfl⟩)
  obtain ⟨g,r⟩ := (E.read c _ hc _ _).mp out
  have mask_eq : mask c = (mask b).map f.toEmbedding := pad_mask b f.toEmbedding
  rw [mask_eq] at g r
  exact ⟨l.order.value_injective g.symm,l.order.value_injective r.symm⟩

theorem grade_map (rows : PreservesRows e) (A : Finset (Fin D.k)) :
    E.p.grade (A.map (D.reindex E e).toEmbedding) = D.p.grade A := by
  rcases A.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · rw [map_empty,E.p.empty,D.p.empty]
  · exact (D.entry_map E e rows hi).1

theorem row_map (rows : PreservesRows e) (A : Finset (Fin D.k)) (i : Fin D.k) :
    E.p.row (A.map (D.reindex E e).toEmbedding) (D.reindex E e i) = D.p.row A i := by
  by_cases hi : i ∈ A
  · exact (D.entry_map E e rows hi).2
  · rw [D.p.outside hi]
    exact E.p.outside ((mem_map' (D.reindex E e).toEmbedding).not.mpr hi)

/-- A stable edge bijection preserving support closure and row tests
induces a surjective embedding of the two admitted blocks. -/
def transport (closed : ∀ F, Closed F ↔ Closed (e '' F)) (rows : PreservesRows e) :
    UnsignedCode.Embedding D.p E.p where
  toEmbedding := (D.reindex E e).toEmbedding
  image_part := (D.part_map E e closed univ).mp D.admissible.laws.whole
  part := D.part_map E e closed
  grade := D.grade_map E e rows
  row := D.row_map E e rows

theorem transport_apply (closed : ∀ F, Closed F ↔ Closed (e '' F))
    (rows : PreservesRows e) (i : Fin D.k) :
    E.edge (D.transport E e closed rows i) = e (D.edge i) :=
  D.reindex_apply E e i

theorem transport_surjective (closed : ∀ F, Closed F ↔ Closed (e '' F))
    (rows : PreservesRows e) : Function.Surjective (D.transport E e closed rows) :=
  (D.reindex E e).surjective

end Transport

end DecodedBlock

end VCSimpler.FO.Auxiliary
