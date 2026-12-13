module

public import VCSimpler.Intervals

/-! # Two binary profiles incompatible over one point

On the interval from 0 to n+1, settle only 0. With distinct colors
no surviving point has its color. In a second copy give 0 the color
of n+1. Every joint realization over 0 needs at least n+2 top colors.
-/

@[expose] public section

namespace VCSimpler.ColorFork

open Intervals

variable (n : ℕ) {ξ : Ordinal.{0}} (pos : 0 < ξ)

noncomputable abbrev root := chart pos (fun _ : Fin 1 => False)
noncomputable abbrev donor := chart pos (fun i : Fin (n+2) => i ≠ 0)

def paint (i : Fin (n+2)) := if i = 0 then n+1 else i.val
def atZero : Fin 1 ↪ Fin (n+2) := ⟨fun _ => 0,Function.injective_of_subsingleton _⟩

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def Copy (A : Chart X ξ) (c : X → ℕ) (B : Chart Y ξ) (d : Y → ℕ) (f : X ↪ Y) :=
  A.Embeds B f ∧ ∀ x y, d (f x) = d (f y) ↔ c x = c y

theorem root_copy (c : Fin (n+2) → ℕ) :
    Copy (root pos) Fin.val (donor n pos) c (atZero n) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro S
    have all {m} {T : Finset (Fin m)} (h : T.card ≤ 1) : Interval T := by
      intro x y z hx hy l r
      have e := Finset.card_le_one.mp h x hx y hy
      exact (le_antisymm l (r.trans_eq e.symm)) ▸ hx
    have small : S.card ≤ 1 := by simpa using Finset.card_le_univ S
    exact iff_of_true (all small) (all (by rw [Finset.card_map]; exact small))
  · intro S T
    exact Finset.map_subset_map.symm
  · intro S x hx
    change (tables _).row S x = (tables _).row (S.map _) _
    simp [tables,hx]
  · intro x
    simp [root,donor,chart,atZero]
  · intro x y
    rw [Subsingleton.elim x y]
    simp

/-- The two displayed coordinates generate the entire donor. -/
theorem endpoints {V} (h : (donor n pos).tables.closed V) (l : 0 ∈ V)
    (r : Fin.last (n+1) ∈ V) : V = Finset.univ :=
  Finset.eq_univ_of_forall fun i => h l r (Fin.zero_le i) (Fin.le_last i)

noncomputable def support (C : Chart X ξ) (c : X → ℕ) := (finalTop C.label).image c

theorem active (i : Fin (n+2)) : i ∈ finalTop (donor n pos).label ↔ i ≠ 0 := by
  simp [donor,chart,finalTop]

theorem count : (finalTop (donor n pos).label).card = n+1 := by
  have eq : finalTop (donor n pos).label = Finset.univ.erase 0 := by
    ext i
    rw [active]
    simp
  rw [eq,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  omega

theorem budget : (support (donor n pos) Fin.val).card = n+1 := by
  rw [support,Finset.card_image_of_injective _ Fin.val_injective,count]

theorem same_budget : support (donor n pos) (paint n) = support (donor n pos) Fin.val :=
  Finset.image_congr fun i hi => ite_eq_right ((active n pos i).mp hi)

theorem grade_one : (donor n pos).tables.grade (finalTop (donor n pos).label) = 1 :=
  grade (Finset.card_pos.mp (by rw [count]; omega))

theorem overflow {B : Chart X ξ} {c : X → ℕ} {f g : Fin (n+2) ↪ X}
    (l : Copy (donor n pos) Fin.val B c f)
    (r : Copy (donor n pos) (paint n) B c g)
    (over : f 0 = g 0) :
    n+1 < (support B c).card := by
  let S := finalTop (donor n pos).label
  let z := Fin.last (n+1)
  have hz : z ∈ S := (active n pos z).mpr (by simp [z,Fin.ext_iff])
  have top {u : Fin (n+2) ↪ X} {a} (h : Copy (donor n pos) a B c u)
      {i : Fin (n+2)} (hi : i ∈ S) : u i ∈ finalTop B.label :=
    mem_finalTop.mpr ((h.1.label i).symm.trans (mem_finalTop.mp hi))
  have sub : S.image (c ∘ f) ⊆ support B c := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨f i,top l hi,rfl⟩
  have inj : Function.Injective (c ∘ f) := fun _ _ e => Fin.ext ((l.2 _ _).mp e)
  have sz : (S.image (c ∘ f)).card = n+1 :=
    (Finset.card_image_of_injective _ inj).trans (count n pos)
  rw [← sz]
  apply Finset.card_lt_card
  refine ⟨sub,?_⟩
  intro rev
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (rev
    (Finset.mem_image.mpr ⟨g z,top r hz,rfl⟩ : c (g z) ∈ support B c))
  have same : c (g z) = c (g 0) := (r.2 _ _).mpr (by simp [paint,z,Fin.ext_iff])
  rw [← over] at same
  exact (active n pos i).mp hi (inj (e.trans same))

theorem no_amalgam :
    (root pos).tables.ColorLaw Fin.val ∧
    (donor n pos).tables.ColorLaw Fin.val ∧
    (donor n pos).tables.ColorLaw (paint n) ∧
    Copy (root pos) Fin.val (donor n pos) Fin.val (atZero n) ∧
    Copy (root pos) Fin.val (donor n pos) (paint n) (atZero n) ∧
    (donor n pos).tables.grade (finalTop (donor n pos).label) = 1 ∧
    (support (donor n pos) Fin.val).card = n+1 ∧
    (support (donor n pos) (paint n)).card = n+1 ∧
    ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (B : Chart Y ξ) (c : Y → ℕ),
      (support B c).card ≤ n+1 →
      ¬ ∃ f g, Copy (donor n pos) Fin.val B c f ∧ Copy (donor n pos) (paint n) B c g ∧
        f 0 = g 0 := by
  refine ⟨colors _,colors _,colors _,root_copy n pos _,root_copy n pos _,grade_one n pos,
    budget n pos,by rw [same_budget,budget],?_⟩
  rintro Y _ _ B c bound ⟨_,_,l,r,e⟩
  exact (overflow n pos l r e).not_ge bound

end VCSimpler.ColorFork
