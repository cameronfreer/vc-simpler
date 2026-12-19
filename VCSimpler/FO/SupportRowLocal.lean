module

public import VCSimpler.FO.SupportRowTable

/-! # Locality of the lift and its priority rule
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportRow
open Finset UnsignedCode SupportGrade
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I P Q : Finset ι} {i j : ι} {A B C W : Finset X}
  {p : Data X} {r s u : ℕ → Finset X} {k t : ℕ}


variable {J : Type} {L : Records X J} {R : Family ι X}


variable {q : Data X} {K : Type} {M : Records X K}

/-- Only rounds that lose a point on the given carrier affect the
construction. The matching round may have a different name. -/
def Copies (L : Records X J) (M : Records X K) (C : Finset X) : Prop :=
  ∀ z, (∃ t, L.cut z t ∩ C ≠ L.mask z ∩ C) →
    ∃ y, L.mask z ∩ C = M.mask y ∩ C ∧ restrictTo C (L.cut z) = restrictTo C (M.cut y)

theorem Copies.sub (h : Copies L M C) (a : A ⊆ C) : Copies L M A := by
  rintro z ⟨t,ht⟩
  have gap : L.cut z t ∩ C ≠ L.mask z ∩ C := by
    intro e
    apply ht
    rw [← inter_small (B := L.cut z t) a,e,inter_small a]
  obtain ⟨y,mask,cut⟩ := h z ⟨t,gap⟩
  refine ⟨y,?_,?_⟩
  · rw [← inter_small (B := L.mask z) a,mask,inter_small a]
  rw [restrict_of_eq cut a,restrict_twice a]

theorem Copies.occupied (h : Copies L M C) {z : J} (occ : L.Occupies C B z) :
    ∃ y, M.Occupies C B y ∧ restrictTo C (L.cut z) = restrictTo C (M.cut y) := by
  obtain ⟨mask,t,diff⟩ := occ
  obtain ⟨y,e,u⟩ := h z ⟨t,by rwa [mask]⟩
  exact ⟨y,⟨e.symm.trans mask,t,fun same => diff ((congrFun u t).trans same)⟩,u⟩

theorem guide_ext (f : Copies L M C) (g : Copies M L C) (B : Finset X) :
    L.guide C B = M.guide C B := by
  by_cases ex : ∃ z, L.Occupies C B z
  · obtain ⟨z,hz⟩ := ex
    obtain ⟨y,hy,eq⟩ := f.occupied hz
    rw [Records.guide_eq hz,Records.guide_eq hy,eq]
  have no : ¬ ∃ y, M.Occupies C B y := by
    rintro ⟨y,hy⟩
    obtain ⟨z,hz,_⟩ := g.occupied hy
    exact ex ⟨z,hz⟩
  rw [Records.guide,Records.guide,dite_eq_right ex,dite_eq_right no]

/-- Local agreement includes just the parts inside the cell. Intersection
closure lets us use this even though `Change` quantifies over all parts. -/
structure Common (p q : Data X) (C : Finset X) : Prop where
  left : InterClosed p.part
  right : InterClosed q.part
  cell : p.part C
  same : Union.SameOn p q C

theorem Common.symm (h : Common p q C) : Common q p C :=
  ⟨h.right,h.left,(h.same.part _ (Subset.refl _)).mp h.cell,
    ⟨fun _ sub => (h.same.part _ sub).symm,fun _ sub => (h.same.grade _ sub).symm,
      fun _ sub _ hx => (h.same.row _ sub _ hx).symm⟩⟩

theorem Common.cuts (h : Common p q C) (b : B ⊆ C) : p.cuts B = q.cuts B := by
  funext t
  exact filter_congr fun x hx => by rw [h.same.row _ b x hx]

theorem Common.move (h : Common p q C) (b : B ⊆ C)
    (s : Change p.part p.grade B W) : Change q.part q.grade B W := by
  have w : Change p.part q.grade B W := by
    unfold Change at *
    simpa only [h.same.grade _ (inter_subset_left.trans b)] using s
  exact w.restore b fun _ part => (h.same.part _ inter_subset_left).mpr
    (h.right h.symm.cell part)

theorem Common.legal (h : Common p q C) (b : B ⊆ C)
    (l : Legal p.part p.grade p.cuts B r) : Legal q.part q.grade q.cuts B r := by
  have eq := h.same.grade B b
  refine ⟨l.positive,l.nested,?_,?_,fun t ht => ?_⟩
  · rw [← eq,← h.cuts b]; exact l.cap
  · rw [← eq]; exact h.move b l.start
  exact h.move ((legal_sub l t).trans b) (l.step t (eq.le.trans ht))

theorem Common.next (h : Common p q C) (b : B ⊆ C) (A V F : Finset X) :
    chooseNext p A B V F = chooseNext q A B V F := by
  have same : (fun W => Change p.part p.grade B W ∧ W ∩ A = V) =
      (fun W => Change q.part q.grade B W ∧ W ∩ A = V) := by
    funext W
    exact propext (and_congr ⟨h.move b,h.symm.move b⟩ Iff.rfl)
  unfold chooseNext
  dsimp only
  have iff := Iff.of_eq (congrFun same F)
  split
  next e => exact (ite_eq_left (iff.mp e)).symm
  next e =>
    rw [ite_eq_right (mt iff.mpr e)]
    rw [congrArg Classical.epsilon same]

/-- To compare the policies we only need the lifted sets up to the
ambient cutoff to lie in the cell. This holds for every candidate row
satisfying the policy on the first diagram. -/
theorem Common.lift (h : Common p q C) (b : B ⊆ C)
    (sub : ∀ t ≤ k, lift p B A u r t ⊆ C) :
    Same k (lift p B A u r) (lift q B A u r) := by
  have init : initial p B A r = initial q B A r := by
    unfold initial
    rw [h.same.grade _ b,h.cuts b]
  intro t ht
  induction t with
  | zero => rw [SupportRow.lift,SupportRow.lift,init]
  | succ t ih =>
    have le := Nat.le_of_succ_le ht
    rw [SupportRow.lift,SupportRow.lift,init,h.same.grade _ b,h.next (sub _ le),ih le]

end
end VCSimpler.FO.Unsigned.SupportRow
