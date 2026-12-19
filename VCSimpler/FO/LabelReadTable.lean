module

public import VCSimpler.FO.LabelReadEdges

/-! # Transport of the entire decoded table through a pointed match -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder Finset Survival Unsigned.System Restriction

variable {M N α β : Type} [lang.Structure M] [lang.Structure N]
  {p : ℕ → M} {q : ℕ → N} {i j : ℕ} {a : α → M} {b : α → N}
  {u : β → M} {v : β → N} {A : Laws M} {B : Laws N}
  [DecidableEq M] [DecidableEq N]
  {F : Finset (Run p)} {G : Finset (Run q)}

namespace Match

variable {m : Match p q i a b}
  {D : DecodedBlock A.toLocalLaws (i+1) (supportAt F i)}
  {E : DecodedBlock B.toLocalLaws (i+1) (supportAt G i)}

/-- Matching the actual edges gives a bijection in any pair of local charts. -/
theorem edge_equiv (m : Match p q i a b) (s : Suitable A p i a F)
    (t : Suitable B q i b G) (D : DecodedBlock A.toLocalLaws (i+1) (supportAt F i))
    (E : DecodedBlock B.toLocalLaws (i+1) (supportAt G i)) :
    ∃ f : Fin D.k ≃ Fin E.k, ∀ x, m.Links (D.edge x).val (E.edge (f x)).val := by
  have hit (x : Fin D.k) : ∃ y, m.Links (D.edge x).val (E.edge y).val := by
    obtain ⟨T,hT,l⟩ := m.edge s t (D.edge x).property
    obtain ⟨y,hy⟩ := E.edge.surjective ⟨T,hT⟩
    exact ⟨y,by rw [hy]; exact l⟩
  choose f hf using hit
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,hf⟩
  · intro x y h
    have k := hf x
    rw [h] at k
    exact D.edge.injective (Subtype.ext (k.symm.unique (hf y).symm))
  · intro y
    obtain ⟨S,hS,l⟩ := m.symm.edge t s (E.edge y).property
    obtain ⟨x,hx⟩ := D.edge.surjective ⟨S,hS⟩
    have k := hf x
    rw [hx] at k
    exact ⟨x,E.edge.injective (Subtype.ext (k.unique l.symm))⟩

variable {f : Fin D.k ≃ Fin E.k}

private theorem part_map (h : ∀ x, m.Links (D.edge x).val (E.edge (f x)).val)
    (S : Finset (Fin D.k)) : D.p.part S ↔ E.p.part (S.map f.toEmbedding) := by
  have cover (x : Fin D.k) :
      (D.edge x).val ⊆ S.biUnion (fun j => (D.edge j).val) ↔
      (E.edge (f x)).val ⊆ (S.map f.toEmbedding).biUnion (fun j => (E.edge j).val) := by
    constructor
    · intro sub y hy
      obtain ⟨w,rfl⟩ := (show y ∈ Set.range m.map by rw [m.range]; exact (h x).right hy)
      obtain ⟨j,hj,hw⟩ := mem_biUnion.mp (sub (((h x).mem w).mpr hy))
      exact mem_biUnion.mpr ⟨f j,mem_map_of_mem f.toEmbedding hj,((h j).mem w).mp hw⟩
    · intro sub z hz
      let w : generated p i a := ⟨z,(h x).left hz⟩
      obtain ⟨y,hy,hw⟩ := mem_biUnion.mp (sub (((h x).mem w).mp hz))
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
      exact mem_biUnion.mpr ⟨j,hj,((h j).mem w).mpr hw⟩
  rw [D.part,E.part]
  constructor
  · intro hs y
    obtain ⟨x,rfl⟩ := f.surjective y
    exact fun sub => mem_map_of_mem f.toEmbedding (hs x ((cover x).mpr sub))
  · exact fun hs x sub => (mem_map' f.toEmbedding).mp (hs _ ((cover x).mp sub))

private theorem entry_map (h : ∀ x, m.Links (D.edge x).val (E.edge (f x)).val)
    {S : Finset (Fin D.k)} {x : Fin D.k} (hx : x ∈ S) :
    E.p.grade (S.map f.toEmbedding) = D.p.grade S ∧
    E.p.row (S.map f.toEmbedding) (f x) = D.p.row S x := by
  obtain ⟨c,l,rfl,rfl,hl,read⟩ := D.recover hx
  have mem (j k) : l j k ∈ generated p i a := by
    apply (h (c j)).left
    rw [← hl]
    exact mem_image_of_mem _ (mem_univ k)
  let w : Fin (i+1) → Fin (width (i+1)) → generated p i a :=
    fun j k => ⟨l j k,mem j k⟩
  have hw (j) : univ.image (m.map ∘ w j) = (E.edge ((f ∘ c) j)).val := by
    have z := h (c j)
    rw [← hl] at z
    exact (m.links_list (w j)).unique z
  have out := m.row A B w (g := D.p.grade (TableCode.mask c))
    (r := D.p.row (TableCode.mask c) (c 0)) ((read _ _).mpr ⟨rfl,rfl⟩)
  have eq : TableCode.mask (f ∘ c) = (TableCode.mask c).map f.toEmbedding := by
    rw [map_eq_image,TableCode.mask,TableCode.mask,image_image]
    rfl
  obtain ⟨grade,row⟩ := (E.read_indices (f ∘ c) _ hw _ _).mp out
  rw [eq] at grade row
  exact ⟨grade.symm,row.symm⟩

/-- The edge correspondence preserves parts, grades and all row entries. -/
theorem table (m : Match p q i a b) (s : Suitable A p i a F)
    (t : Suitable B q i b G) (D : DecodedBlock A.toLocalLaws (i+1) (supportAt F i))
    (E : DecodedBlock B.toLocalLaws (i+1) (supportAt G i)) :
    ∃ e : UnsignedCode.Embedding D.p E.p, Function.Surjective e ∧
      ∀ x, m.Links (D.edge x).val (E.edge (e x)).val := by
  obtain ⟨f,h⟩ := m.edge_equiv s t D E
  refine ⟨⟨f.toEmbedding,(part_map (A := A) (B := B) h _).mp D.admissible.laws.whole,part_map (A := A) (B := B) h,?_,?_⟩,
    f.surjective,h⟩
  · intro S
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · rw [map_empty,E.p.empty,D.p.empty]
    · exact (entry_map (A := A) (B := B) h hx).1
  · intro S x
    by_cases hx : x ∈ S
    · exact (entry_map (A := A) (B := B) h hx).2
    · rw [D.p.outside hx]
      exact E.p.outside ((mem_map' f.toEmbedding).not.mpr hx)

end Match

end VCSimpler.FO.Auxiliary.LabelRead
