module

public import Mathlib.Data.Finset.Lattice.Fold

/-! # Cross similarities on the amalgam of two finite levels -/

@[expose] public section

namespace VCSimpler.FO.Similarity

variable {I A B Z : Type*} [LinearOrder I]

/-- Z indexes the shared nodes on this level. Only the two old similarities
are used. This definition also works when Z is empty. -/
def cross (t₀ : I) (z : Finset Z) (a : Z → I) (b : Z → I) : I :=
  (insert t₀ (z.image (fun i => min (a i) (b i)))).sup' (Finset.insert_nonempty ..) id

theorem cross_iff {t₀ t : I} {z : Finset Z} {a b : Z → I} :
    t ≤ cross t₀ z a b ↔ t ≤ t₀ ∨ ∃ i ∈ z, t ≤ a i ∧ t ≤ b i := by
  unfold cross
  rw [Finset.le_sup'_iff]
  simp [le_min_iff]

/-- Similarity cannot decrease on taking parents. -/
theorem parent {W : Type*} {t₀ : I} {z : Finset Z} {w : Finset W}
    {a b : Z → I} {c d : W → I} (p : Z → W)
    (shared : ∀ i ∈ z, p i ∈ w)
    (left : ∀ i ∈ z, a i ≤ c (p i)) (right : ∀ i ∈ z, b i ≤ d (p i)) :
    cross t₀ z a b ≤ cross t₀ w c d := by
  apply cross_iff.mpr
  rcases cross_iff.mp (le_refl (cross t₀ z a b)) with base | ⟨i,h,ha,hb⟩
  · exact .inl base
  · exact .inr ⟨p i,shared i h,ha.trans (left i h),hb.trans (right i h)⟩

structure Level (A I : Type*) [LinearOrder I] (t₀ : I) where
  v : A → A → I
  floor (a b) : t₀ ≤ v a b
  symm (a b) : v a b = v b a
  trans {t : I} {a b c} : t ≤ v a b → t ≤ v b c → t ≤ v a c

variable {t₀ : I}

def glue (L : Level A I t₀) (R : Level B I t₀) (z : Finset Z)
    (l : Z → A) (r : Z → B) (x : A) (y : B) :=
  cross t₀ z (fun i => L.v x (l i)) (fun i => R.v y (r i))

/-- The two mixed triangle inequalities. Swapping the sides and the old
endpoints supplies all permutations. -/
theorem triangle (L : Level A I t₀) (R : Level B I t₀) (z : Finset Z)
    (l : Z → A) (r : Z → B)
    (same : ∀ i ∈ z, ∀ j ∈ z, L.v (l i) (l j) = R.v (r i) (r j))
    (x x' : A) (y : B) (t : I) :
    let u := glue L R z l r
    (t ≤ L.v x x' → t ≤ u x' y → t ≤ u x y) ∧
    (t ≤ u x y → t ≤ u x' y → t ≤ L.v x x') := by
  dsimp only [glue]
  simp only [cross_iff]
  constructor
  · intro h h'
    rcases h' with base | ⟨i,hi,hx,hy⟩
    · exact .inl base
    · exact .inr ⟨i,hi,L.trans h hx,hy⟩
  · rintro (base | ⟨i,hi,hx,hy⟩) (base' | ⟨j,hj,hx',hy'⟩)
    · exact base.trans (L.floor ..)
    · exact base.trans (L.floor ..)
    · exact base'.trans (L.floor ..)
    · have mid : t ≤ L.v (l i) (l j) := by
        rw [same i hi j hj]
        exact R.trans (by rw [R.symm]; exact hy) hy'
      exact L.trans (L.trans hx mid) (by rw [L.symm]; exact hx')

end VCSimpler.FO.Similarity
