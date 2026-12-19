module

public import VCSimpler.FO.FaceSeedData
public import VCSimpler.FO.FacePathWeights
public import VCSimpler.FO.FacePathLink

/-! # Pair weights and their maxima on the initial path -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels.Placed

open Finset Unsigned Auxiliary Prefix

variable {G X : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)] (h : L.Placed)

include h

private theorem weight_below (i j : ℕ) : Below (th G i) (th G j) ↔ i < j := by
  simp [h.below,th]

/-- At vertex sort k the numerical pair weights are those of level k+1. -/
theorem weights : WeightLaws (Base G) := by
  constructor
  · intro k x y hx hy ne
    obtain ⟨a,rfl⟩ := (h.vert (k+1) x).mp hx
    obtain ⟨b,rfl⟩ := (h.vert (k+1) y).mp hy
    exact ⟨_,(h.weight (k+1) _ _ _).mpr
      ⟨a,b,rfl,rfl,fun eq => ne (congrArg (put G (k+1)) eq),rfl⟩⟩
  · intro k x y u hw
    obtain ⟨a,b,rfl,rfl,ne,rfl⟩ := (h.weight (k+1) _ _ _).mp hw
    exact ⟨(h.vert (k+1) _).mpr ⟨a,rfl⟩,(h.vert (k+1) _).mpr ⟨b,rfl⟩,
      (put G (k+1)).injective.ne ne,(h.ord _).mpr ⟨_,rfl⟩⟩
  · intro k x y u hw
    obtain ⟨a,b,rfl,rfl,ne,rfl⟩ := (h.weight (k+1) _ _ _).mp hw
    exact (h.weight (k+1) _ _ _).mpr
      ⟨b,a,rfl,rfl,ne.symm,congrArg (th G) (L.pair_comm a b)⟩
  · intro k x y u v hu hv
    obtain ⟨a,b,rfl,rfl,_,rfl⟩ := (h.weight (k+1) _ _ _).mp hu
    obtain ⟨c,d,hc,hd,_,rfl⟩ := (h.weight (k+1) _ _ _).mp hv
    rw [(put G (k+1)).injective hc,(put G (k+1)).injective hd]
  · intro k x y u hw
    obtain ⟨a,b,rfl,rfl,_,rfl⟩ := (h.weight (k+1) _ _ _).mp hw
    by_cases zero : Prefix.pair L.cost e (k+1) a b = 0
    · exact .inl ((h.threshold 0 _).mpr (congrArg (th G) zero))
    exact .inr ⟨th G (k+1),(h.threshold _ _).mpr rfl,
      (h.weight_below _ _).mpr (L.pair_heavy zero)⟩

/-- The weight of a set is the threshold for the mass of its vertices
at this level. The default threshold covers zero mass, even for the empty set. -/
theorem setWeight_iff_mass {n : ℕ} [NeZero n] (S : Set (Base G)) (U : Finset (Vert G n))
    (mem : ∀ a, put G n a ∈ S ↔ a ∈ U) (u : Base G) :
    SetWeight (n-1) S u ↔ u = th G (mass L.cost e n U) := by
  have bound (w) (hw : w ∈ weightValues (n-1) S) :
      ∃ i ≤ mass L.cost e n U, w = th G i := by
    rcases hw with low | ⟨x,hx,y,hy,p⟩
    · exact ⟨0,Nat.zero_le _,(h.threshold 0 w).mp low⟩
    obtain ⟨a,b,rfl,rfl,_,rfl⟩ := (h.weight n _ _ _).mp p
    exact ⟨_,L.pair_le_mass ((mem a).mp hx) ((mem b).mp hy),rfl⟩
  have hit : th G (mass L.cost e n U) ∈ weightValues (n-1) S := by
    by_cases zero : mass L.cost e n U = 0
    · exact .inl ((h.threshold 0 _).mpr (congrArg (th G) zero))
    obtain ⟨a,ha,b,hb,ne,eq⟩ := L.mass_attained zero
    exact .inr ⟨_,(mem a).mpr ha,_,(mem b).mpr hb,
      (h.weight n _ _ _).mpr ⟨a,b,rfl,rfl,ne,congrArg (th G) eq⟩⟩
  constructor
  · intro hu
    obtain ⟨i,hi,rfl⟩ := bound u hu.1
    exact congrArg (th G) (le_antisymm hi (le_of_not_gt fun lt =>
      hu.2 _ hit ((h.weight_below _ _).mpr lt)))
  · rintro rfl
    refine ⟨hit,fun w hw => ?_⟩
    obtain ⟨i,hi,rfl⟩ := bound w hw
    exact fun lt => hi.not_gt ((h.weight_below _ _).mp lt)

private theorem weight_of_lists {n : ℕ} [NeZero n] {a b : Fin (width n) → Vert G n}
    {u : Base G} (hu : SetWeight (n-1)
      (Set.range (put G n ∘ a) ∪ Set.range (put G n ∘ b)) u) :
    u = th G (mass L.cost e n (univ.image a ∪ univ.image b)) := by
  refine (h.setWeight_iff_mass _ _ ?_ u).mp hu
  intro x
  simp only [Set.mem_union,Set.mem_range,Function.comp_apply,(put G n).injective.eq_iff,
    Finset.mem_union,mem_image,mem_univ,true_and]

/-- The maximum on the two output edges cannot exceed that on the inputs. -/
theorem mapWeights (n : ℕ) [NeZero n] : MapWeightLaws n (Base G) := by
  intro z a b y r f g u v hu hv
  obtain ⟨a',y',_,rfl,rfl,left⟩ := (h.tr n z a y).mp f.1
  obtain ⟨b',r',_,rfl,rfl,right⟩ := (h.tr n z b r).mp g.1
  rw [h.weight_of_lists (n := n) hu,h.weight_of_lists (n := n+1) hv,h.weight_below]
  exact (left.weight_le right).not_gt

end VCSimpler.FO.FacePool.Levels.Placed
