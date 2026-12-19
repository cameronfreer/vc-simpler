module

public import VCSimpler.FO.FaceShape

/-! # Finite names for the points visible in a transversal -/

@[expose] public section

namespace VCSimpler.FO.FacePool.Shape

open Finset Unsigned
noncomputable section

variable {G X I : Type} {F : FaceFamily G X}
  [DecidableEq G] [DecidableEq X] [DecidableEq I]

/-- Name a point by the image of its support and its index in its home face.
The cutoff makes the index total even on supports with repeated prefix
values. Within a transversal the index is always below the cutoff. -/
def names (H : Shape F) (q : G → I) [Fintype I] :
    Names F q (Finset I × Fin (H.size (Fintype.card I) + 1)) where
  name x := ((F.support x).image q,
    ⟨min (FaceFamily.Labels.home F x).choose.val (H.size (Fintype.card I)),
      Nat.lt_succ_of_le (min_le_right _ _)⟩)
  supp := Prod.fst
  span _ := rfl
  inj := by
    intro s full x hx y hy eq
    have sx := (F.mem s x).mp hx
    have sy := (F.mem s y).mp hy
    have same : F.support x = F.support y :=
      image_injOn_powerset_of_injOn full.inj (mem_powerset.mpr sx)
        (mem_powerset.mpr sy) (congrArg Prod.fst eq)
    have bound : s.card ≤ Fintype.card I := by
      rw [← card_image_of_injOn full.inj]
      exact card_le_univ _
    have small (z : X) (sub : F.support z ⊆ s) :
        (FaceFamily.Labels.home F z).choose.val ≤ H.size (Fintype.card I) := by
      apply (FaceFamily.Labels.home F z).choose.isLt.le.trans
      rw [H.padded]
      exact H.mono.monotone ((card_le_card sub).trans bound)
    have index := congrArg (fun a => a.2.val) eq
    simp only [min_eq_left (small x sx), min_eq_left (small y sy)] at index
    have recover {u v : Finset G} (i : Fin (F.size u)) (j : Fin (F.size v))
        (h : u = v) (e : i.val = j.val) : F.pos u i = F.pos v j := by
      subst v
      rw [Fin.ext e]
    exact (FaceFamily.Labels.home F x).choose_spec.symm.trans
      ((recover _ _ same index).trans (FaceFamily.Labels.home F y).choose_spec)

end
end VCSimpler.FO.FacePool.Shape
