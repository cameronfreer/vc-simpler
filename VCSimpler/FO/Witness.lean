module

public import VCSimpler.FO.Terminal
public import VCSimpler.FO.Weak

/-! # Admitted stars witnessing high grades at a successor

The size and the common departure offset coincide. Even on smaller masks
the entries respect the cardinality bound from the finite table axioms. -/

@[expose] public section

namespace VCSimpler.FO.Intrinsic

open Chart

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {ξ β : Ordinal.{0}} {n : ℕ}

namespace Witness

def tables (n : ℕ) : Tables (Fin n) where
  closed V := V.card ≤ 1 ∨ V = Finset.univ
  empty_closed := .inl (by simp)
  univ_closed := .inr rfl
  singleton_closed _ := .inl (by simp)
  inter_closed {U V} hu hv := by
    rcases hu with small | rfl
    · exact .inl ((Finset.card_le_card Finset.inter_subset_left).trans small)
    · simpa using hv
  binary _ _ := by simp
  order := inferInstance
  row B x := if x ∈ B then B.card else 0
  row_pos hx := by simp [hx, Finset.card_pos.mpr ⟨_,hx⟩]
  row_outside hx := by simp [hx]

theorem thin (W B : Finset (Fin n)) : (tables n).Thin W B ↔ W ⊆ B := Iff.rfl

theorem closed (V : Finset (Fin n)) :
    (tables n).closed V ↔ V.card ≤ 1 ∨ V = Finset.univ := Iff.rfl

theorem row {B : Finset (Fin n)} {x} (hx : x ∈ B) : (tables n).row B x = B.card := by
  simp [tables,hx]

theorem row_bound (B : Finset (Fin n)) (x) : (tables n).row B x ≤ B.card := by
  by_cases hx : x ∈ B
  · exact (row hx).le
  · rw [(tables n).row_outside hx]
    exact Nat.zero_le _

theorem grade (B : Finset (Fin n)) : (tables n).grade B = B.card := by
  apply le_antisymm (Finset.sup_le fun x _ => row_bound B x)
  rcases B.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  · exact (row hx).symm.le.trans ((tables n).row_le_grade hx)

theorem minimal_iff (B V : Finset (Fin n)) :
    (tables n).MinimalOver B V ↔ B ⊆ V := by
  constructor
  · intro h
    exact Finset.inter_eq_left.mp (h _ Finset.inter_subset_left (by simp))
  · intro sub W hw eq
    exact Finset.Subset.antisymm hw (by
      rw [Finset.inter_eq_left.mpr sub] at eq
      exact eq ▸ Finset.inter_subset_left)

theorem lawful_iff (B : Finset (Fin n)) (r : Fin n → ℕ∞) :
    (tables n).Lawful B r ↔ ∀ x ∈ B, (B.card : ℕ∞) ≤ r x := by
  constructor
  · intro h x hx
    rw [← row hx]
    exact h.row_le hx
  · intro h
    refine ⟨.inr (fun x hx => min_eq_right (by rw [grade]; exact h x hx)),
      fun _ hx => (Tables.mem_threshold.mp hx).1, ?_⟩
    intro k _ x hx
    obtain ⟨mem,le⟩ := Tables.mem_threshold.mp hx
    exact Tables.mem_threshold.mpr ⟨mem,(ENat.natCast_le_natCast.mpr (Nat.le_succ k)).trans le⟩

theorem legal (n : ℕ) : (tables n).Legal where
  trace _ hw := Finset.inter_subset_inter_right hw
  lift {V R B} _ hr := by
    change R ⊆ B ∩ V at hr
    exact ⟨R,hr.trans Finset.inter_subset_left,
      Finset.inter_eq_left.mpr (hr.trans Finset.inter_subset_right)⟩
  row_lawful {V B} _ := by
    apply (lawful_iff ..).mpr
    intro x hx
    rw [row (Finset.mem_inter.mp hx).1]
    exact ENat.natCast_le_natCast.mpr (Finset.card_le_card Finset.inter_subset_left)
  minimal _ hm := by
    rw [Finset.inter_eq_left.mpr ((minimal_iff ..).mp hm)]
    exact ⟨rfl,fun _ _ => rfl⟩
  nonminimal _ _ _ _ hx := (row (Finset.mem_inter.mp hx).1).trans (grade _).symm

theorem weak (n : ℕ) : (tables n).WeakLegal :=
  (legal n).toWeakLegal fun _ _ _ => row_bound _ _

/-- Every proper part has at most one point, so no nontrivial offer
can fit strictly below a proper trigger. -/
theorem admitted {c : Block n ξ} (ht : c.tables = tables n) : Admitted n (zero c) := by
  rw [Admitted]
  constructor
  · intro m lt a f emb
    have cl : (tables n).closed (carrier f) := ht ▸ (emb.closed _).mp a.tables.univ_closed
    have small : m ≤ 1 := by
      rcases (closed _).mp cl with h | h
      · simpa [carrier] using h
      · have eq := congrArg Finset.card h
        simp [carrier] at eq
        omega
    interval_cases m
    · exact admitted_empty _
    · exact admitted_singleton _
  · rintro j _ o _ _ f ⟨⟨S,cl,ne,sz,_⟩,_⟩
    change c.tables.closed S at cl
    rw [ht,closed] at cl
    have := cl.resolve_right ne
    have := o.nontrivial
    have := o.small
    omega

/-- All points depart together in round β. -/
noncomputable def departing (d : ℕ+) (lt : β < ξ) : Block d.val ξ where
  tables := tables d.val
  legal := legal _
  label _ := some (β,d)
  visible _ := by simp [Stamp.project,lt]
  blocks γ _ := by
    apply (lawful_iff ..).mpr
    intro x _
    simp only [Stamp.offset]
    split
    · apply ENat.natCast_le_natCast.mpr
      simpa using Finset.card_le_univ (startingMask (fun _ : Fin d.val => some (β,d)) γ)
    · exact le_top

variable (d : ℕ+) (lt : β < ξ)

theorem start (γ : Ordinal.{0}) (h : γ ≤ β) :
    startingMask (departing d lt).label γ = Finset.univ := by
  ext
  simp [startingMask,departing,Stamp.Present,h]

theorem at_grade : (departing d lt).atGrade β = d.val := by
  unfold atGrade
  rw [start d lt β le_rfl]
  exact (grade _).trans (by simp)

theorem empty_top : finalTop (departing d lt).label = ∅ := by
  ext
  simp [finalTop,departing]

theorem fixed (i : Fin 0 ↪ Fin d.val) : (departing d lt).Fixed i := by
  unfold Fixed
  rw [empty_top]
  exact fun _ sub _ => Finset.subset_empty.mp sub

end Witness

namespace System.Receiver

variable {X : Type} [DecidableEq X] {M : System X} {l : X → Stamp}

theorem star (h : M.Receiver ξ l) (d : ℕ+) (lt : β < ξ) :
    ∃ f, M.Displays l (Witness.departing d lt) f := by
  let c := Witness.departing d lt
  let i : Fin 0 ↪ Fin d.val := ⟨Fin.elim0,Function.injective_of_subsingleton _⟩
  have part : c.tables.closed (carrier i) := by
    apply Or.inl
    simp [carrier]
  obtain ⟨f,hf⟩ := h.empty (c.restrict i part)
  obtain ⟨g,hg,_⟩ := h.receive hf (Witness.admitted (c := c) rfl)
    (c.restrict_embeds i part) (Witness.fixed d lt i)
  exact ⟨g,hg⟩

theorem simultaneous (h : M.Receiver (Order.succ ξ) l) (d : ℕ+) :
    ∃ f : Fin d.val ↪ X, ∀ i, l (f i) = some (ξ,d) := by
  obtain ⟨f,hf⟩ := h.star d (Order.lt_succ ξ)
  exact ⟨f,hf.2⟩

theorem projected_grade (h : M.Receiver (Order.succ ξ) l) (d : ℕ+) :
    ∃ (c : Block d.val ξ) (f : Fin d.val ↪ X),
      M.Displays (fun x => (l x).project ξ) c f ∧ c.topGrade = d.val := by
  obtain ⟨f,hf⟩ := h.star d (Order.lt_succ ξ)
  refine ⟨_,f,hf.project (Order.le_succ ξ),?_⟩
  unfold topGrade
  rw [Chart.top_after_projection]
  exact Witness.at_grade d (Order.lt_succ ξ)

theorem projected_gradeBound (h : M.Receiver (Order.succ ξ) l) :
    M.gradeBound ξ (fun x => (l x).project ξ) = ⊤ := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro k
  obtain ⟨c,f,hf,eq⟩ := h.projected_grade ⟨k+1,Nat.succ_pos _⟩
  have le : (c.topGrade : ℕ∞) ≤ M.gradeBound ξ (fun x => (l x).project ξ) :=
    System.View.grade_le ⟨_,c,f,hf⟩
  rw [eq] at le
  exact iff_of_true ((ENat.natCast_le_natCast.mpr (Nat.le_succ k)).trans le) le_top

end System.Receiver
end VCSimpler.FO.Intrinsic
