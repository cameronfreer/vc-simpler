module

public import VCSimpler.ColorFork
public import VCSimpler.Palette
public import VCSimpler.UniformProtection

/-! # The degree calculation for colored chart bounds

This is the finite test across all bounds, before identifying the bounds
with receivers at a limit. At height one, passing from named to unnamed
charts turns set inclusion into comparison of cardinalities.
-/

@[expose] public section

namespace VCSimpler.Colored

open ColorFork Cardinal

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {ξ : Ordinal.{0}}

def Fits (A : Chart X ξ) (a : X → ℕ) (k : ℕ∞) (S : Set ℕ) : Prop :=
  (A.topGrade : ℕ∞) ≤ k ∧
  (A.topGrade = 1 → k = 1 → ∃ e : Equiv.Perm ℕ, ∀ x ∈ support A a, e x ∈ S)

theorem fits_iff (A : Chart X ξ) (a : X → ℕ) (k : ℕ∞) (S : Set ℕ) :
    Fits A a k S ↔ (A.topGrade : ℕ∞) ≤ k ∧
      (A.topGrade = 1 → k = 1 → ((support A a).card : ℕ∞) ≤ (Palette.code S).1) := by
  have eq : (Palette.code (↑(support A a) : Set ℕ)).1 = (support A a).card := by
    simp [Palette.code]
  unfold Fits
  rw [← eq]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => Palette.fits

def Below (A : Chart X ξ) (a : X → ℕ) (B : Chart Y ξ) (b : Y → ℕ) :=
  ∀ k S, Fits B b k S → Fits A a k S

/-- Comparison of the actual permission predicates, with no total order
assumed on the named palettes. -/
theorem below_iff (A : Chart X ξ) (a : X → ℕ) (B : Chart Y ξ) (b : Y → ℕ) :
    Below A a B b ↔ A.topGrade ≤ B.topGrade ∧
      (A.topGrade = 1 → B.topGrade = 1 → (support A a).card ≤ (support B b).card) := by
  constructor
  · intro h
    have fit := h B.topGrade (support B b)
      ⟨le_rfl,fun _ _ => ⟨Equiv.refl _,fun _ hx => hx⟩⟩
    obtain ⟨le,col⟩ := (fits_iff ..).mp fit
    refine ⟨ENat.natCast_le_natCast.mp le,fun ha hb => ?_⟩
    have hc := col ha (by rw [hb,Nat.cast_one])
    simpa [Palette.code] using hc
  · rintro ⟨le,col⟩ k S ok
    obtain ⟨bd,p⟩ := (fits_iff ..).mp ok
    refine (fits_iff ..).mpr ⟨(ENat.natCast_le_natCast.mpr le).trans bd,fun ha hk => ?_⟩
    have hb : B.topGrade = 1 := by
      apply le_antisymm _ (ha ▸ le)
      exact ENat.natCast_le_natCast.mp (by simpa [hk] using bd)
    exact (ENat.natCast_le_natCast.mpr (col ha hb)).trans (p hb hk)

/-- No common extension in the principal list of ANY grade-one chart
of positive support size, even if the extension has arbitrary tables. -/
theorem principal_failure (pos : 0 < ξ) (A : Chart X ξ) (a : X → ℕ)
    (ha : A.topGrade = 1) {n} (hn : (support A a).card = n+1) :
    Below (donor n pos) Fin.val A a ∧ Below (donor n pos) (paint n) A a ∧
    ∀ (B : Chart Y ξ) (b : Y → ℕ) (f g : Fin (n+2) ↪ Y),
      Copy (donor n pos) Fin.val B b f → Copy (donor n pos) (paint n) B b g →
      f 0 = g 0 → ¬ Below B b A a := by
  have d1 : (donor n pos).topGrade = 1 := grade_one n pos
  refine ⟨(below_iff ..).mpr ⟨by rw [d1,ha],fun _ _ => by rw [budget,hn]⟩,
    (below_iff ..).mpr ⟨by rw [d1,ha],fun _ _ => by rw [same_budget,budget,hn]⟩,?_⟩
  intro B b f g l r e le
  obtain ⟨gr,col⟩ := (below_iff ..).mp le
  have h := overflow n pos l r e
  have ne : finalTop B.label ≠ ∅ := by
    intro he
    simp [support,he] at h
  have nz := mt B.tables.grade_eq_zero_iff.mp ne
  have g1 : B.topGrade = 1 := by
    change B.topGrade ≠ 0 at nz
    omega
  exact h.not_ge ((col g1 ha).trans_eq hn)

end VCSimpler.Colored
