module

public import VCSimpler.FO.SupportRowLift

/-! # Local requirements on a row of a finite ideal

Only strict subideals are consulted. A maximal inactive cell must follow
the fixed lift policy. This allows the same cell to be removed last
in two different ideals.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportRow
open Finset UnsignedCode SupportGrade
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I P Q : Finset ι} {i j : ι} {A B C W : Finset X}
  {p : Data X} {r s u : ℕ → Finset X} {k t : ℕ}


/-- An indexed family of rounds. On a fixed carrier, only one round
starting at a given remainder can actually lose a point. -/
structure Records (X J : Type) [DecidableEq X] where
  mask : J → Finset X
  cut : J → Seq X
  unique : ∀ {C i j}, mask i ∩ C = mask j ∩ C →
    (∃ t, cut i t ∩ C ≠ mask i ∩ C) → (∃ t, cut j t ∩ C ≠ mask j ∩ C) → i = j

abbrev Family (ι X : Type) := Finset ι → Finset X → Seq X

variable {J : Type} {L : Records X J} {R : Family ι X}

def Early (D : Diagram ι X) (L : Records X J) (I : Finset ι) (B : Finset X) (z : J) : Prop :=
  L.mask z ∩ D.carrier I = B ∧ L.cut z (D.grade I B) ∩ D.carrier I ≠ B

def Records.OnCells (L : Records X J) (D : Diagram ι X) : Prop :=
  ∀ i j, Legal D.data.part D.data.grade D.data.cuts
    (L.mask i ∩ D.cell j) (restrictTo (D.cell j) (L.cut i))

def Records.Occupies (L : Records X J) (C B : Finset X) (z : J) : Prop :=
  L.mask z ∩ C = B ∧ ∃ t, L.cut z t ∩ C ≠ B

def Records.guide (L : Records X J) (C B : Finset X) : Seq X :=
  if ex : ∃ z, L.Occupies C B z then restrictTo C (L.cut ex.choose) else fun _ => B

theorem Records.guide_eq {z : J} (occ : L.Occupies C B z) :
    L.guide C B = restrictTo C (L.cut z) := by
  have ex : ∃ z, L.Occupies C B z := ⟨z,occ⟩
  have w := ex.choose_spec
  have eq := L.unique (w.1.trans occ.1.symm) (by rw [w.1]; exact w.2)
    (by rw [occ.1]; exact occ.2)
  rw [guide,dite_eq_left ex,eq]

def stay (B : Finset X) : Seq X := fun _ => B

theorem stay_legal (p : Data X) (B : Finset X) :
    Legal p.part p.grade p.cuts B (stay B) :=
  ⟨fun _ _ => rfl,fun _ => Subset.refl _,.inr fun _ _ => rfl,
    Change.refl _,fun _ _ => Change.refl _⟩

/-- If the two grades tie, only the first alternative is available. -/
def Fits (k h : ℕ) (B : Finset X) (r s : Seq X) : Prop :=
  Same h r s ∨ h < k ∧ Same h r (stay B)

omit [DecidableEq X] in
theorem Fits.tie {h : ℕ} (f : Fits k h B r s) (eq : h = k) : Same k r s := by
  subst h
  exact f.resolve_right (fun c => lt_irrefl _ c.1)

def MaximalIn (D : Diagram ι X) (I : Finset ι) (j : ι) : Prop :=
  j ∈ I ∧ D.Ideal (I.erase j)

/-- The input on the root is read from the proposed row itself. -/
def Follows (D : Diagram ι X) (L : Records X J) (B : Finset X) (j : ι)
    (k : ℕ) (r : Seq X) : Prop :=
  Same k (restrictTo (D.cell j) r)
    (lift D.data (B ∩ D.cell j) (D.root j)
      (L.guide (D.cell j) (B ∩ D.cell j)) (restrictTo (D.root j) r))

structure Good (D : Diagram ι X) (L : Records X J) (R : Family ι X)
    (I : Finset ι) (B : Finset X) (r : Seq X) : Prop where
  sub : ∀ t, r t ⊆ B
  high : ∀ t, D.grade I B < t → r t = ∅
  cells : ∀ j ∈ I, Legal D.data.part D.data.grade D.data.cuts
    (B ∩ D.cell j) (restrictTo (D.cell j) r)
  tie : ∀ j ∈ I, D.d B j = D.grade I B → restrictTo (D.cell j) r = D.data.cuts (B ∩ D.cell j)
  prior : ∀ Q, D.Ideal Q → Q ⊂ I →
    Fits (D.grade I B) (D.grade Q B) (B ∩ D.carrier Q)
      (restrictTo (D.carrier Q) r) (R Q (B ∩ D.carrier Q))
  record : ∀ z, L.mask z ∩ D.carrier I = B → L.cut z (D.grade I B) ∩ D.carrier I ≠ B →
    Same (D.grade I B) r (restrictTo (D.carrier I) (L.cut z))
  policy : ∀ j, MaximalIn D I j → D.d B j = D.a B j → Follows D L B j (D.grade I B) r

def Valid (D : Diagram ι X) (L : Records X J) (R : Family ι X) (I : Finset ι) : Prop :=
  ∀ B ⊆ D.carrier I, Good D L R I B (R I B)

def Prior (D : Diagram ι X) (L : Records X J) (R : Family ι X) (I : Finset ι) : Prop :=
  ∀ Q, D.Ideal Q → Q ⊂ I → Valid D L R Q

theorem Prior.sub (pr : Prior D L R I) (sub : P ⊆ I) : Prior D L R P :=
  fun Q hq lt => pr Q hq ⟨lt.1.trans sub,fun h => lt.2 (sub.trans h)⟩

theorem Good.whole (g : Good D L R I B r) (h : D.Coherent) (hi : D.Ideal I)
    (b : B ⊆ D.carrier I) :
    Legal (D.tests I) (D.grade I) (fun _ => r) B r :=
  h.legal_of_cells hi b (fun t => (g.sub t).trans b) (.inl fun _ _ => rfl) g.cells

theorem Valid.smaller (v : Valid D L R I) (b : B ⊆ D.carrier I)
    (hq : D.Ideal Q) (sub : Q ⊆ I) :
    Fits (D.grade I B) (D.grade Q B) (B ∩ D.carrier Q)
      (restrictTo (D.carrier Q) (R I B)) (R Q (B ∩ D.carrier Q)) := by
  by_cases eq : Q = I
  · subst Q
    rw [inter_eq_left.mpr b]
    exact .inl fun t _ => inter_eq_left.mpr (((v B b).sub t).trans b)
  exact (v B b).prior Q hq (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)

theorem Valid.agree (v : Valid D L R I) (pr : Prior D L R I)
    (b : B ⊆ D.carrier I) (hq : D.Ideal Q) (sub : Q ⊆ I)
    (eq : D.grade Q B = D.grade I B) :
    restrictTo (D.carrier Q) (R I B) = R Q (B ∩ D.carrier Q) := by
  have vq : Valid D L R Q := by
    by_cases e : Q = I
    · exact e.symm ▸ v
    exact pr Q hq (Finset.ssubset_iff_subset_ne.mpr ⟨sub,e⟩)
  apply ((v.smaller b hq sub).tie eq).ext
  · intro t ht
    rw [restrict_apply,(v B b).high t ht,empty_inter]
  · intro t ht
    exact (vq _ inter_subset_right).high _ (by rw [D.grade_trace hq,eq]; exact ht)

theorem Valid.within (v : Valid D L R I) (pr : Prior D L R I)
    (hi : D.Ideal I) (hq : D.Ideal Q) (sub : Q ⊆ I) (b : B ⊆ D.carrier Q) :
    R I B = R Q B := by
  have bi := b.trans (D.carrier_mono sub)
  have eq := v.agree pr bi hq sub (D.grade_of_subset hq hi sub b).symm
  rw [inter_eq_left.mpr b] at eq
  funext t
  exact (inter_eq_left.mpr (((v B bi).sub t).trans b)).symm.trans (congrFun eq t)

theorem Good.atCell (g : Good D L R I B r) (h : D.Coherent)
    (hi : D.Ideal I) (hj : j ∈ I) (b : B ⊆ D.cell j) :
    r = D.data.cuts B := by
  have tie : D.d B j = D.grade I B := by
    rw [Diagram.d,inter_eq_left.mpr b,h.grade_cell hi hj b]
  have e := g.tie j hj tie
  rw [inter_eq_left.mpr b] at e
  exact (show restrictTo (D.cell j) r = r from
    funext fun t => inter_eq_left.mpr ((g.sub t).trans b)).symm.trans e

theorem Records.restrict_legal (l : L.OnCells D) (hi : D.Ideal I)
    (h : D.Coherent) (z : J) (row : Finset X → Seq X)
    (cap : Permitted (D.grade I) row (L.mask z ∩ D.carrier I)
      (restrictTo (D.carrier I) (L.cut z))) :
    Legal (D.tests I) (D.grade I) row (L.mask z ∩ D.carrier I)
      (restrictTo (D.carrier I) (L.cut z)) := by
  refine h.legal_of_cells hi inter_subset_right (fun _ => inter_subset_right) cap ?_
  intro j hj
  simp only [restrict_apply,inter_assoc,inter_eq_right.mpr (D.cell_sub hj)]
  exact l z j

theorem Records.reduces (l : L.OnCells D) (h : D.Coherent)
    (hi : D.Ideal I) (z : J) (le : D.grade I (L.mask z) ≤ k) :
    D.Sim I (L.mask z ∩ D.carrier I) (L.cut z k ∩ D.carrier I) := by
  have leg := restrict_legal l hi h z (fun _ => restrictTo (D.carrier I) (L.cut z))
    (.inl fun _ _ => rfl)
  exact (h.change_tests hi).mp (reaches leg (by rw [D.grade_trace hi]; exact le))

theorem Valid.records (v : Valid D L R I) (h : D.Coherent)
    (hi : D.Ideal I) (l : L.OnCells D) (z : J) :
    Legal (D.tests I) (D.grade I) (R I) (L.mask z ∩ D.carrier I)
      (restrictTo (D.carrier I) (L.cut z)) := by
  apply Records.restrict_legal l hi h
  by_cases e : L.cut z (D.grade I (L.mask z ∩ D.carrier I)) ∩ D.carrier I = L.mask z ∩ D.carrier I
  · right
    intro t ht
    have leg := Records.restrict_legal l hi h z (fun _ => restrictTo (D.carrier I) (L.cut z))
      (.inl fun _ _ => rfl)
    exact Subset.antisymm (legal_sub leg t) (e.ge.trans (leg.subset ht))
  exact .inl ((v _ inter_subset_right).record z rfl e).symm

/-- Whole-ideal roots must carry the row already computed on that ideal.
Internal roots need no extra agreement assumption. -/
def RootRows (D : Diagram ι X) (R : Family ι X) (j : ι) : Prop :=
  (∃ i ∈ D.pred j, D.root j ⊆ D.cell i) ∨
    ∃ Q, D.Retained Q ∧ Q ⊆ D.pred j ∧ D.carrier Q = D.root j ∧ D.Matches Q ∧
      ∀ U ⊆ D.root j, R Q U = D.data.cuts U

theorem root_rows (orig : RootRows D R j) (h : D.Coherent)
    (hp : D.Ideal P) (pre : D.pred j ⊆ P) (v : Valid D L R P) (pr : Prior D L R P)
    (b : B ⊆ D.root j) : R P B = D.data.cuts B := by
  rcases orig with ⟨i,ip,small⟩ | ⟨Q,hq,qp,cq,_,matchR⟩
  · exact (v B (b.trans (D.root_sub pre))).atCell h hp (pre ip) (b.trans small)
  have bq : B ⊆ D.carrier Q := by rwa [cq]
  exact (v.within pr hp hq.ideal (qp.trans pre) bq).trans (matchR B b)

end
end VCSimpler.FO.Unsigned.SupportRow
