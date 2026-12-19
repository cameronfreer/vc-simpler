module

public import VCSimpler.FO.SupportRowCore

/-! # Comparing two extensions across an inactive cell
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


theorem restrict_self (sub : ∀ t, r t ⊆ A) : restrictTo A r = r :=
  funext fun t => inter_eq_left.mpr (sub t)

theorem inter_small (sub : A ⊆ C) : B ∩ C ∩ A = B ∩ A := by
  rw [inter_assoc,inter_eq_right.mpr sub]

theorem MaximalIn.sub (m : MaximalIn D I j) (hp : D.Ideal P) (pi : P ⊆ I)
    (jp : j ∈ P) : MaximalIn D P j := by
  refine ⟨jp,?_⟩
  intro i ip a ai
  obtain ⟨ne,mem⟩ := mem_erase.mp ip
  exact mem_erase.mpr ⟨(mem_erase.mp (m.2 (mem_erase.mpr ⟨ne,pi mem⟩) ai)).1,hp mem ai⟩

theorem erase_pre (hi : D.Ideal I) (hj : j ∈ I) : D.pred j ⊆ I.erase j := by
  intro i ip
  exact mem_erase.mpr ⟨by rintro rfl; exact D.irrefl _ ip,hi hj ip⟩

theorem trace_inactive (hj : j ∈ I) (e : D.d B j = D.a B j) :
    D.d (B ∩ D.carrier I) j = D.a (B ∩ D.carrier I) j := by
  rw [Diagram.d,Diagram.a,inter_small (D.cell_sub hj),
    inter_small ((D.root_sub_cell j).trans (D.cell_sub hj))]
  exact e

theorem inactive_grade (e : D.d B j = D.a B j) :
    D.data.grade (B ∩ D.cell j ∩ D.root j) = D.data.grade (B ∩ D.cell j) := by
  rw [inter_small (D.root_sub_cell j)]
  exact e.symm

theorem Follows.of_trace (hj : j ∈ I) (f : Follows D L (B ∩ D.carrier I) j k r) :
    Follows D L B j k r := by
  unfold Follows at f
  rwa [inter_small (D.cell_sub hj)] at f

theorem follows_stay (h : D.Coherent) (L : Records X J) (e : D.d B j = D.a B j)
    (le : D.d B j ≤ k) : Follows D L B j k (stay B) := by
  have eq := inactive_grade e
  let u := L.guide (D.cell j) (B ∩ D.cell j)
  have ls : Legal D.data.part D.data.grade D.data.cuts (B ∩ D.cell j ∩ D.root j)
      (restrictTo (D.root j) (stay B)) := by
    rw [inter_small (D.root_sub_cell j)]
    exact stay_legal _ _
  obtain ⟨leg,tr⟩ := lift_legal (h.pieces j) h.closed inter_subset_right (h.roots j) eq u ls
  exact (constant_lift (h.pieces j) h.closed inter_subset_right (h.roots j) eq leg le
    ((congrFun tr k).trans (inter_small (D.root_sub_cell j)).symm)).symm

theorem follows_record (h : D.Coherent) (l : L.OnCells D) (e : D.d B j = D.a B j)
    (le : D.d B j ≤ k) {z : J} (mask : L.mask z ∩ D.cell j = B ∩ D.cell j) :
    Follows D L B j k (L.cut z) := by
  by_cases occ : ∃ t, L.cut z t ∩ D.cell j ≠ B ∩ D.cell j
  · have leg := l z j
    rw [mask] at leg
    unfold Follows
    rw [Records.guide_eq (show L.Occupies (D.cell j) (B ∩ D.cell j) z from ⟨mask,occ⟩),
      ← restrict_twice (D.root_sub_cell j) (L.cut z),
      lift_priority (h.pieces j) h.closed inter_subset_right (h.roots j) (inactive_grade e) leg]
    exact fun _ _ => rfl
  have same : restrictTo (D.cell j) (L.cut z) = restrictTo (D.cell j) (stay B) :=
    funext fun t => by_contra fun ne => occ ⟨t,ne⟩
  have root := restrict_of_eq same (D.root_sub_cell j)
  rw [restrict_twice (D.root_sub_cell j)] at root
  unfold Follows
  rw [same,root]
  exact follows_stay h L e le

/-- The two schedules need only agree on the old portion of the smaller
ideal up to its own grade. Their ambient cutoffs may differ. -/
theorem propagate {m : ℕ} (hj : j ∈ Q) (hq : D.Ideal Q)
    (le : D.d B j ≤ m) (mk : m ≤ k)
    (fr : Follows D L B j k r) (fs : Follows D L B j m s)
    (old : Same m (restrictTo (D.carrier (Q.erase j)) r)
      (restrictTo (D.carrier (Q.erase j)) s)) :
    Same m (restrictTo (D.carrier Q) r) (restrictTo (D.carrier Q) s) := by
  have root := old.restrict (D.root j)
  rw [restrict_twice (D.root_sub (erase_pre hq hj)),
    restrict_twice (D.root_sub (erase_pre hq hj))] at root
  unfold Follows at fr fs
  have cell := ((fr.mono mk).trans (lift_same _ _ _ _ le root)).trans fs.symm
  have carrier : D.carrier Q = D.cell j ∪ D.carrier (Q.erase j) := by
    rw [← D.carrier_insert,insert_erase hj]
  intro t ht
  have cj := cell t ht
  have before := old t ht
  simp only [restrict_apply] at cj before ⊢
  rw [carrier,inter_union_distrib_left,inter_union_distrib_left,cj,before]

/-- In the tied case, a legal cell schedule with the prescribed root
cap has the prescribed cap on the entire cell. -/
theorem cap_of_trace (cell : Union.Presented p C) (cl : InterClosed p.part)
    (b : B ⊆ C) (a : p.part A) (eq : p.grade (B ∩ A) = p.grade B)
    (leg : Legal p.part p.grade p.cuts B r) (tie : p.grade B = k)
    (tr : restrictTo A r = p.cuts (B ∩ A)) :
    clip k r = p.cuts B := by
  subst k
  apply Same.ext (k := p.grade B) _ (fun _ ht => clip_high ht) (fun _ ht => Union.cuts_high _ _ ht)
  apply (same_clip _ _).trans
  rcases leg.cap with c | c
  · exact c
  rw [← cuts_tie cell cl b a eq] at tr
  have full : p.cuts B (p.grade B) ∩ A = B ∩ A := by
    have hit := congrFun tr (p.grade B)
    simp only [restrict_apply,c _ le_rfl] at hit
    exact hit.symm
  exact Same.trans c (constant_lift cell cl b a eq (row_self cell cl b) le_rfl full).symm

end
end VCSimpler.FO.Unsigned.SupportRow
