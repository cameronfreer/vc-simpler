module

public import VCSimpler.FO.SupportRowPlan

/-! # Recovering integer rows and assembling a retained block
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


/-- Recover a numerical entry from its bounded sequence of threshold sets. -/
def entry (k : ℕ) (r : Seq X) (x : X) : ℕ :=
  ((range (k+1)).filter fun t => x ∈ r t).sup id

def row (D : Diagram ι X) (L : Records X J) (I : Finset ι) (B : Finset X) : X → ℕ :=
  entry (D.grade I B) (plan D L I B)

theorem entry_spec (full : r 1 = B) (start : r 0 = B)
    (nested : ∀ t, r (t+1) ⊆ r t) (bound : ∀ t, k < t → r t = ∅) :
    (∀ x ∈ B, 0 < entry k r x ∧ entry k r x ≤ k) ∧
    (∀ x ∉ B, entry k r x = 0) ∧
    ∀ t, (B.filter fun x => t ≤ entry k r x) = r t := by
  let times (x : X) := (range (k+1)).filter fun t => x ∈ r t
  have anti := antitone_nat_of_succ_le (f := r) nested
  have mem {x t} (hx : x ∈ r t) : x ∈ B := by rw [← start]; exact anti (Nat.zero_le t) hx
  have hit {x t} (hx : x ∈ r t) : t ∈ times x := by
    have le : t ≤ k := le_of_not_gt fun gt => by rw [bound t gt] at hx; contradiction
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),hx⟩
  have last (x) (hx : x ∈ B) : entry k r x ∈ times x := by
    have ne : (times x).Nonempty := ⟨0,hit (by rwa [start])⟩
    obtain ⟨t,ht,e⟩ := exists_mem_eq_sup _ ne id
    change entry k r x = t at e
    rwa [e]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    refine ⟨le_sup (f := id) (hit (show x ∈ r 1 by rwa [full])),?_⟩
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (last x hx)).1)
  · intro x hx
    have eq : times x = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht =>
      hx (mem (mem_filter.mp ht).2)
    change (times x).sup id = 0
    simp [eq]
  · intro t
    ext x
    rw [mem_filter]
    exact ⟨fun h => anti h.2 (mem_filter.mp (last x h.1)).2,
      fun hx => ⟨mem hx,le_sup (f := id) (hit hx)⟩⟩

theorem row_spec (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I)
    (roots : Roots D L I) (b : B ⊆ D.carrier I) :
    (∀ x ∈ B, 0 < row D L I B x ∧ row D L I B x ≤ D.grade I B) ∧
    (∀ x ∉ B, row D L I B x = 0) ∧
    ∀ t, (B.filter fun x => t ≤ row D L I B x) = plan D L I B t := by
  have g := valid_plan h l hi roots B b
  have leg := g.whole h.coherent hi b
  exact entry_spec (leg.positive _ le_rfl) (leg.positive _ (by decide)) leg.nested g.high

theorem row_within (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I) (roots : Roots D L I)
    (hq : D.Ideal Q) (qi : Q ⊆ I) (b : B ⊆ D.carrier Q) :
    row D L I B = row D L Q B := by
  unfold row
  rw [D.grade_of_subset hq hi qi b,
    (valid_plan h l hi roots).within (prior_plan h l roots) hi hq qi b]

theorem row_tie (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I) (roots : Roots D L I)
    (b : B ⊆ D.carrier I) (a : D.data.part A) (loc : D.Located I A)
    (tie : D.grade I (B ∩ A) = D.grade I B) :
    ∀ x ∈ B ∩ A, row D L I B x = row D L I (B ∩ A) x := by
  have tr := (valid_plan h l hi roots).tie_local (prior_plan h l roots) h.coherent hi b a loc tie
  intro x hx
  have test (t : ℕ) : t ≤ row D L I B x ↔ t ≤ row D L I (B ∩ A) x := by
    have cut := congrFun tr t
    rw [restrict_apply,← (row_spec h l hi roots b).2.2,
      ← (row_spec h l hi roots (inter_subset_left.trans b)).2.2] at cut
    simpa only [mem_filter,mem_inter,(mem_inter.mp hx).1,(mem_inter.mp hx).2,true_and,and_true]
      using (show x ∈ _ ↔ x ∈ _ from Iff.of_eq (congrArg (fun W => x ∈ W) cut))
  exact le_antisymm ((test _).mp le_rfl) ((test _).mpr le_rfl)

variable [Fintype X]

theorem covered (cover : D.carrier I = univ) (B : Finset X) : B ⊆ D.carrier I := by
  rw [cover]; exact subset_univ _

/-- `table` uses the existing parts, the support grade and the newly
chosen rows. It contains no additional parts for auxiliary ideals. -/
def table (h : D.Ready) (l : L.OnCells D) (hi : D.Retained I) (roots : Roots D L I)
    (cover : D.carrier I = univ) : Data X :=
  h.coherent.withRows hi.ideal (row D L I)
    (fun {_ _} hx => ((row_spec h l hi.ideal roots (covered cover _)).1 _ hx).1)
    (fun {_ _} hx => ((row_spec h l hi.ideal roots (covered cover _)).1 _ hx).2)
    (fun {_ _} hx => (row_spec h l hi.ideal roots (covered cover _)).2.1 _ hx)

theorem table_cuts (h : D.Ready) (l : L.OnCells D) (hi : D.Retained I) (roots : Roots D L I)
    (cover : D.carrier I = univ) : (table h l hi roots cover).cuts = plan D L I := by
  funext B t
  exact (row_spec h l hi.ideal roots (covered cover B)).2.2 t

theorem table_laws (h : D.Ready) (l : L.OnCells D) (hi : D.Retained I) (roots : Roots D L I)
    (cover : D.carrier I = univ) : Laws (table h l hi roots cover) := by
  have v := valid_plan h l hi.ideal roots
  have pr := prior_plan h l roots
  apply h.laws hi cover (table h l hi roots cover) rfl rfl
  · intro B A a
    rw [table_cuts]
    exact v.trace_local pr h hi.ideal (covered cover B) a (hi.located a (covered cover _))
  · intro B A a e t
    rw [table_cuts]
    exact congrFun (v.tie_local pr h.coherent hi.ideal (covered cover B) a
      (hi.located a (covered cover _)) e) t

theorem table_cell (h : D.Ready) (l : L.OnCells D) (hi : D.Retained I) (roots : Roots D L I)
    (cover : D.carrier I = univ) (hj : j ∈ I) :
    Union.SameOn D.data (table h l hi roots cover) (D.cell j) := by
  refine ⟨fun _ _ => Iff.rfl,fun _ b => (h.coherent.grade_cell hi.ideal hj b).symm,?_⟩
  intro B b x hx
  have cuts := (valid_plan h l hi.ideal roots B (covered cover _)).atCell h.coherent hi.ideal hj b
  rw [← table_cuts h l hi roots cover] at cuts
  have test (t : ℕ) : t ≤ (table h l hi roots cover).row B x ↔ t ≤ D.data.row B x := by
    simpa only [Data.cuts,mem_filter,hx,true_and] using
      Iff.of_eq (congrArg (fun W => x ∈ W) (congrFun cuts t))
  exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)

theorem table_records (h : D.Ready) (l : L.OnCells D) (hi : D.Retained I) (roots : Roots D L I)
    (cover : D.carrier I = univ) (z : J) :
    let p := table h l hi roots cover
    Legal p.part p.grade p.cuts (L.mask z) (L.cut z) := by
  have recd := (valid_plan h l hi.ideal roots).records h.coherent hi.ideal l z
  have res : restrictTo univ (L.cut z) = L.cut z := restrict_self fun _ => subset_univ _
  rw [cover,inter_univ,res] at recd
  dsimp only
  rw [table_cuts]
  exact (h.coherent.legal_iff hi (covered cover _)).mpr recd

end
end VCSimpler.FO.Unsigned.SupportRow
