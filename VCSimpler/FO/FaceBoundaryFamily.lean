module

public import VCSimpler.FO.FaceFamilyLabels
public import VCSimpler.FO.FaceBoundarySize

/-! # A supported family from finite placements in common coordinates

Only coordinates that occur on their own support are points. Inclusion
of faces then recovers the entire incidence relation.
-/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels
noncomputable section

variable {G J : Type} {n : Finset G → ℕ}
  (e : ∀ s, Fin (n s) ↪ (Finset G × ℕ))

/-- The carrier omits all unused indices at every support. -/
abbrev FamilyPoint := {x : Finset G × ℕ // x ∈ univ.map (e x.1)}

variable (p : ∀ s, Data (Fin (n s)))
  (adm : ∀ s, Admissible (p s))
  (inc : ∀ ⦃s t⦄, s ⊆ t → ∃ i : Embedding (p s) (p t), i.toEmbedding.trans (e t) = e s)
  (home : ∀ s, ∀ x ∈ univ.map (e s), x.1 ⊆ s ∧ x ∈ univ.map (e x.1))

include inc home in
theorem family_mem_iff (s : Finset G) (x : Finset G × ℕ) :
    x ∈ univ.map (e s) ↔ x.1 ⊆ s ∧ x ∈ univ.map (e x.1) := by
  refine ⟨home s x,?_⟩
  rintro ⟨sub,hx⟩
  obtain ⟨i,eq⟩ := inc sub
  rw [← eq,← map_map] at hx
  exact map_subset_map.mpr (subset_univ _) hx

/-- The original enumeration with its codomain restricted to actual points. -/
def familyPos (s : Finset G) : Fin (n s) ↪ FamilyPoint e where
  toFun i := ⟨e s i,(home s _ (mem_map_of_mem _ (mem_univ i))).2⟩
  inj' _ _ h := (e s).injective (congrArg Subtype.val h)

theorem familyPos_eq (s t : Finset G) (i : Fin (n s)) (j : Fin (n t)) :
    familyPos e home s i = familyPos e home t j ↔ e s i = e t j :=
  Subtype.ext_iff

/-- Package the finite tables without changing their sizes or enumerations. -/
def family : FaceFamily G (FamilyPoint e) where
  support x := x.val.1
  size := n
  pos := familyPos e home
  block := p
  adm := adm
  mem := by
    intro s x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact (home s _ (mem_map_of_mem (e s) (mem_univ i))).1
    · intro h
      have hit := (family_mem_iff e p inc home s x.val).mpr ⟨h,x.property⟩
      obtain ⟨i,hi,eq⟩ := mem_map.mp hit
      exact mem_map.mpr ⟨i,hi,Subtype.ext eq⟩
  inc := by
    intro s t sub
    obtain ⟨i,eq⟩ := inc sub
    exact ⟨i,Function.Embedding.ext fun x => Subtype.ext (DFunLike.congr_fun eq x)⟩

@[simp] theorem family_size : (family e p adm inc home).size = n := rfl

@[simp] theorem family_block (s : Finset G) :
    (family e p adm inc home).block s = p s := rfl

@[simp] theorem family_pos_val (s : Finset G) (i : Fin (n s)) :
    ((family e p adm inc home).pos s i).val = e s i := rfl

@[simp] theorem family_support (x : FamilyPoint e) :
    (family e p adm inc home).support x = x.val.1 := rfl

include inc home in
theorem family_inter [DecidableEq G] (s t : Finset G) :
    univ.map (e s) ∩ univ.map (e t) = univ.map (e (s ∩ t)) := by
  ext x
  rw [mem_inter,family_mem_iff e p inc home s x,family_mem_iff e p inc home t x,
    family_mem_iff e p inc home (s ∩ t) x]
  exact ⟨fun h => ⟨subset_inter h.1.1 h.2.1,h.1.2⟩,
    fun h => ⟨⟨h.1.trans inter_subset_left,h.2⟩,⟨h.1.trans inter_subset_right,h.2⟩⟩⟩

include home in
theorem family_boundary [DecidableEq G] (s : Finset G) (x : Finset G × ℕ) :
    x ∈ s.ssubsets.biUnion (fun t => univ.map (e t)) ↔
      x.1 ⊂ s ∧ x ∈ univ.map (e x.1) := by
  rw [mem_biUnion]
  constructor
  · rintro ⟨t,ht,hx⟩
    obtain ⟨sub,h⟩ := home t x hx
    exact ⟨Finset.ssubset_of_subset_of_ssubset sub (mem_ssubsets.mp ht),h⟩
  · exact fun h => ⟨x.1,mem_ssubsets.mpr h.1,h.2⟩

include inc home in
/-- The union of proper faces is exactly the old part of this placement. -/
theorem family_boundary_eq [DecidableEq G] (s : Finset G) :
    s.ssubsets.biUnion (fun t => univ.map (e t)) =
      (univ.map (e s)).filter (fun x => x.1 ≠ s) := by
  ext x
  rw [family_boundary e home,mem_filter,family_mem_iff e p inc home s x,
    Finset.ssubset_iff_subset_ne]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

/-- Read a mask in the original coordinates by forgetting the carrier proof. -/
theorem family_map_val (s : Finset G) (B : Finset (Fin (n s))) :
    (B.map ((family e p adm inc home).pos s)).map
      (⟨Subtype.val,Subtype.val_injective⟩ : FamilyPoint e ↪ Finset G × ℕ) = B.map (e s) := by
  change (B.map (familyPos e home s)).map
    (⟨Subtype.val,Subtype.val_injective⟩ : FamilyPoint e ↪ Finset G × ℕ) = B.map (e s)
  rw [map_map]
  rfl

variable [LinearOrder J] (l : ∀ s, Fin (n s) → Mark J)
  (lab : ∀ s, Labelled (p s) (l s))
  (agree : ∀ ⦃s t⦄, s ⊆ t → ∀ i j, e s i = e t j → l s i = l t j)

omit [LinearOrder J] in
/-- A label-preserving embedding for each inclusion suffices to check
the compatibility premise of `familyLabels`. -/
theorem family_agree_of_inc
    (lift : ∀ ⦃s t⦄, s ⊆ t → ∃ i : Embedding (p s) (p t),
      i.toEmbedding.trans (e t) = e s ∧ ∀ x, l t (i x) = l s x) :
    ∀ ⦃s t⦄, s ⊆ t → ∀ i j, e s i = e t j → l s i = l t j := by
  intro s t sub i j eq
  obtain ⟨a,ha,marks⟩ := lift sub
  have hit : e t (a i) = e s i := DFunLike.congr_fun ha i
  exact (marks i).symm.trans (congrArg (l t) ((e t).injective (hit.trans eq)))

def familyLabels : (family e p adm inc home).Labels J where
  mark := l
  valid := lab
  compatible := fun _ _ sub i j eq => agree sub i j (congrArg Subtype.val eq)

@[simp] theorem familyLabels_read (s : Finset G) (i : Fin (n s)) :
    (familyLabels e p adm inc home l lab agree).marks (familyPos e home s i) = l s i :=
  (familyLabels e p adm inc home l lab agree).read s i

omit [LinearOrder J] in
/-- Compare through the smallest common face. Only the two faces and
their subfaces need to have been constructed. -/
theorem family_mark_eq {s t : Finset G} {i : Fin (n s)} {j : Fin (n t)}
    (hs : (e s i).1 ⊆ s ∧ e s i ∈ univ.map (e (e s i).1))
    (ht : (e t j).1 ⊆ t)
    (left : ∀ u ⊆ s, ∀ k, e u k = e s i → l u k = l s i)
    (right : ∀ u ⊆ t, ∀ k, e u k = e t j → l u k = l t j)
    (eq : e s i = e t j) : l s i = l t j := by
  obtain ⟨k,_,hk⟩ := mem_map.mp hs.2
  have sub : (e s i).1 ⊆ t := by rw [eq]; exact ht
  exact (left _ hs.1 k hk).symm.trans (right _ sub k (hk.trans eq))

end
end VCSimpler.FO.Unsigned.FaceBoundary
