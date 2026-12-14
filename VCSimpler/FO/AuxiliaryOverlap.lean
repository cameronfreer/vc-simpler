module

public import VCSimpler.FO.AuxiliaryDecodeBlock
public import VCSimpler.FO.UnsignedAtlas

/-! # Agreement of decoded blocks on common edges

At a fixed level the vertex union detects closedness, and one listing
with a chosen first edge reads the same grade and entry in either block.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.DecodedBlock

open FirstOrder FirstOrder.Language Finset UnsignedCode
open TableCode (mask)

variable {M : Type} [lang.Structure M] [DecidableEq M] {n : ℕ} [NeZero n]
  {l : LocalLaws M} {U V : Finset M} (D : DecodedBlock l n U) (E : DecodedBlock l n V)

/-- Forget the proof of membership in the containing edge family. -/
def actual : Fin D.k ↪ Finset M :=
  D.edge.toEmbedding.trans (Function.Embedding.subtype _)

theorem actual_mem (i : Fin D.k) : D.actual i ∈ edgesOn l n U :=
  (D.edge i).property

theorem univ_map_actual : univ.map D.actual = edgesOn l n U := by
  ext A
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact D.actual_mem i
  · intro h
    let B : ↥(edgesOn l n U) := ⟨A,h⟩
    exact mem_map.mpr ⟨D.edge.symm B,mem_univ _,congrArg Subtype.val (D.edge.apply_symm_apply B)⟩

/-- Closedness of a mask can be read without reference to its ambient chart. -/
theorem part_iff_edgesOn (B : Finset (Fin D.k)) :
    D.p.part B ↔ edgesOn l n ((B.map D.actual).biUnion id) = B.map D.actual := by
  have union : (B.map D.actual).biUnion id = B.biUnion D.actual := by
    rw [map_eq_image,image_biUnion]
    rfl
  rw [union,D.part]
  have sub : B.biUnion D.actual ⊆ U :=
    biUnion_subset.mpr fun i _ => ((mem_edgesOn l).mp (D.actual_mem i)).1
  constructor
  · intro closed
    apply Subset.antisymm
    · intro A h
      obtain ⟨s,edge⟩ := (mem_edgesOn l).mp h
      have hu := (mem_edgesOn l).mpr ⟨s.trans sub,edge⟩
      rw [← D.univ_map_actual] at hu
      obtain ⟨i,_,rfl⟩ := mem_map.mp hu
      exact mem_map_of_mem D.actual (closed i s)
    · intro A h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact (mem_edgesOn l).mpr ⟨subset_biUnion_of_mem D.actual hi,
        ((mem_edgesOn l).mp (D.actual_mem i)).2⟩
  · intro eq i hi
    apply (mem_map' D.actual).mp
    rw [← eq]
    exact (mem_edgesOn l).mpr ⟨hi,((mem_edgesOn l).mp (D.actual_mem i)).2⟩

/-- The row that reads the chosen point in the first chart can also
be read in the second chart, with exactly the same ordered lists. -/
theorem entry_agree {B : Finset (Fin D.k)} {C : Finset (Fin E.k)}
    (eq : B.map D.actual = C.map E.actual) {x : Fin D.k} (hx : x ∈ B)
    {y : Fin E.k} (xy : D.actual x = E.actual y) :
    D.p.grade B = E.p.grade C ∧ D.p.row B x = E.p.row C y := by
  obtain ⟨b,a,hb,hx',ha,read⟩ := D.recover hx
  have mem (i) : D.actual (b i) ∈ C.map E.actual := by
    rw [← eq,← hb]
    exact mem_map_of_mem _ (mem_image_of_mem b (mem_univ i))
  choose c hc using fun i => mem_map.mp (mem i)
  have images : E.actual ∘ c = D.actual ∘ b := funext fun i => (hc i).2
  have mask_eq : mask c = C := by
    apply map_injective E.actual
    rw [← eq,← hb,mask,mask,map_eq_image,map_eq_image,image_image,image_image,images]
  have first_eq : c 0 = y := by
    apply E.actual.injective
    rw [(hc 0).2,hx',xy]
  have lists (i) : univ.image (a i) = (E.edge (c i)).val :=
    (ha i).trans (hc i).2.symm
  have r := (E.read_indices c a lists _ _).mp ((read _ _).mpr ⟨rfl,rfl⟩)
  rwa [mask_eq,first_eq] at r

/-- Same-level coherence in the form required by `Unsigned.Atlas.agree`. -/
theorem agree (B : Finset (Fin D.k)) (C : Finset (Fin E.k))
    (eq : B.map D.actual = C.map E.actual) :
    (D.p.part B ↔ E.p.part C) ∧ D.p.grade B = E.p.grade C ∧
      ∀ x ∈ B, ∀ y ∈ C, D.actual x = E.actual y → D.p.row B x = E.p.row C y := by
  refine ⟨by rw [D.part_iff_edgesOn,E.part_iff_edgesOn,eq],?_,
    fun _ hx _ _ xy => (D.entry_agree E eq hx xy).2⟩
  rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · have hc : C = ∅ := map_eq_empty.mp (eq.symm.trans (map_empty _))
    rw [hc,D.p.empty,E.p.empty]
  · have h : D.actual x ∈ C.map E.actual := eq ▸ mem_map_of_mem _ hx
    obtain ⟨y,_,hy⟩ := mem_map.mp h
    exact (D.entry_agree E eq hx hy.symm).1

section Inclusion

variable (sub : edgesOn l n U ⊆ edgesOn l n V)

/-- The unique reindexing that keeps each actual edge fixed. -/
def inclusionIndex : Fin D.k ↪ Fin E.k where
  toFun i := E.edge.symm ⟨D.actual i,sub (D.actual_mem i)⟩
  inj' := by
    intro i j h
    exact D.actual.injective (congrArg (fun a : ↥(edgesOn l n V) => a.val)
      (E.edge.symm.injective h))

theorem inclusionIndex_actual (i : Fin D.k) :
    E.actual (D.inclusionIndex E sub i) = D.actual i :=
  congrArg Subtype.val (E.edge.apply_symm_apply ⟨D.actual i,sub (D.actual_mem i)⟩)

theorem inclusionIndex_map (B : Finset (Fin D.k)) :
    B.map D.actual = (B.map (D.inclusionIndex E sub)).map E.actual := by
  rw [map_map]
  exact congrArg (fun f => B.map f)
    (Function.Embedding.ext fun i => (D.inclusionIndex_actual E sub i).symm)

/-- Inclusion of the underlying edge families is a closed block embedding.
No inclusion between the ambient vertex sets is needed. -/
def inclusion : UnsignedCode.Embedding D.p E.p where
  toEmbedding := D.inclusionIndex E sub
  image_part := (D.agree E _ _ (D.inclusionIndex_map E sub univ)).1.mp D.admissible.laws.whole
  part B := (D.agree E _ _ (D.inclusionIndex_map E sub B)).1
  grade B := (D.agree E _ _ (D.inclusionIndex_map E sub B)).2.1.symm
  row B x := by
    by_cases hx : x ∈ B
    · exact ((D.agree E _ _ (D.inclusionIndex_map E sub B)).2.2 x hx _
        (mem_map_of_mem _ hx) (D.inclusionIndex_actual E sub x).symm).symm
    · rw [D.p.outside hx]
      exact E.p.outside ((mem_map' (D.inclusionIndex E sub)).not.mpr hx)

theorem inclusion_actual (i : Fin D.k) :
    E.actual (D.inclusion E sub i) = D.actual i :=
  D.inclusionIndex_actual E sub i

theorem inclusion_trans_actual :
    (D.inclusion E sub).toEmbedding.trans E.actual = D.actual :=
  Function.Embedding.ext (D.inclusion_actual E sub)

theorem exists_embedding (h : edgesOn l n U ⊆ edgesOn l n V) :
    ∃ i : UnsignedCode.Embedding D.p E.p, i.toEmbedding.trans E.actual = D.actual :=
  ⟨D.inclusion E h,D.inclusion_trans_actual E h⟩

end Inclusion

/-- The entire overlap, as opposed to an arbitrary common mask, is
automatically closed in both charts. -/
theorem overlap :
    ∃ B : Finset (Fin D.k), ∃ C : Finset (Fin E.k),
      B.map D.actual = edgesOn l n U ∩ edgesOn l n V ∧
      C.map E.actual = B.map D.actual ∧ D.p.part B ∧ E.p.part C := by
  let F := edgesOn l n U ∩ edgesOn l n V
  have du : F ⊆ univ.map D.actual := by rw [D.univ_map_actual]; exact inter_subset_left
  have ev : F ⊆ univ.map E.actual := by rw [E.univ_map_actual]; exact inter_subset_right
  obtain ⟨B,_,hb⟩ := subset_map_iff.mp du
  obtain ⟨C,_,hc⟩ := subset_map_iff.mp ev
  have eq := hb.symm.trans hc
  suffices part : D.p.part B from ⟨B,C,hb.symm,eq.symm,part,(D.agree E B C eq).1.mp part⟩
  rw [D.part_iff_edgesOn,← hb]
  have su : F.biUnion id ⊆ U := biUnion_subset.mpr fun A h =>
    ((mem_edgesOn l).mp (mem_inter.mp h).1).1
  have sv : F.biUnion id ⊆ V := biUnion_subset.mpr fun A h =>
    ((mem_edgesOn l).mp (mem_inter.mp h).2).1
  ext A
  constructor
  · intro h
    obtain ⟨s,a⟩ := (mem_edgesOn l).mp h
    exact mem_inter.mpr ⟨(mem_edgesOn l).mpr ⟨s.trans su,a⟩,
      (mem_edgesOn l).mpr ⟨s.trans sv,a⟩⟩
  · intro h
    exact (mem_edgesOn l).mpr ⟨subset_biUnion_of_mem id h,
      ((mem_edgesOn l).mp (mem_inter.mp h).1).2⟩

end VCSimpler.FO.Auxiliary.DecodedBlock
