module

public import VCSimpler.FO.GraphTupleBound
public import VCSimpler.FO.CarrierReduction
public import VCSimpler.FO.CenterTupleBound

/-! # The least carrier size of a realized graph process

A graph of process rank r has at most |r| tuple classes in each finite
arity at stabilization. Closing under one-point extensions gives an
induced representative of size |r|, and the rank bound gives minimality.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal Cardinal TauCeti

section Model

variable {V : Type} {G : SimpleGraph V}
  (sat : letI := model G; V ⊨ Auxiliary.graphTheory)

include sat

/-- Countable ranks use countability at each countable depth. At higher
ranks the finite center codes use labels from a height bounded by the rank. -/
theorem tuple_card_le_rank_card (n : ℕ) :
    letI := model G
    #(Quotient (bfTupleSetoid lang (fun _ : Unit => V) (processRank G) n)) ≤
      (processRank G).card := by
  let := model G
  have inf := Ordinal.aleph0_le_card.mpr (omega_le_processRank G sat)
  rcases lt_or_ge (processRank G) ω₁ with low | high
  · have : Countable (Quotient (bfTupleSetoid lang (fun _ : Unit => V) (processRank G) n)) :=
      countable_bfTupleSetoid G sat _ low n
    exact mk_le_aleph0.trans inf
  obtain ⟨α,sys,le⟩ := infinite_system_of_high_rank sat high
  let := T2.decode Auxiliary.lang G
  obtain ⟨Q,f,small,eq⟩ := center_tuple_code sys n
  exact tuple_card_of_owner_code sat inf (processRank G) n
    (small.trans (max_le inf (Ordinal.card_le_card le))) f (fun a b h => eq a b h _)

/-- The minimum is attained by an induced subgraph containing any
prescribed set of at most the minimum size. -/
theorem minimum_induced {A : Set V} (size : #A ≤ (processRank G).card) :
    ∃ S : Set V, #S = (processRank G).card ∧ A ⊆ S ∧
      GraphClass Auxiliary.graphTheory G (G.induce S) :=
  minimum_induced_of_tuple_bound sat (tuple_card_le_rank_card sat) size

/-- A fixed vertex type realizes this process exactly when it has enough points. -/
theorem graphProcess_mem_on_iff (Y : Type) :
    graphProcess G ∈ realizedProcessesOn Y ↔ (processRank G).card ≤ #Y :=
  graphProcess_mem_on_iff_of_tuple_bound sat (tuple_card_le_rank_card sat) Y

/-- The possible carrier sizes form the final interval starting at |r|. -/
theorem graphProcess_mem_size_iff (κ : Cardinal.{0}) :
    graphProcess G ∈ realizedProcessesOfSize κ ↔ (processRank G).card ≤ κ :=
  graphProcess_mem_size_iff_of_tuple_bound sat (tuple_card_le_rank_card sat) κ

theorem graphTypes_nonempty_iff (Y : Type) :
    Nonempty (GraphTypes Auxiliary.graphTheory G Y) ↔ (processRank G).card ≤ #Y :=
  (graphTypes_nonempty_iff_mem_on G Y).trans (graphProcess_mem_on_iff sat Y)

/-- On every uncountable carrier of sufficient size the process has the
maximum possible number of rigid realizations up to isomorphism. -/
theorem maximal_rigid_of_rank_card (Y : Type) [Uncountable Y]
    (room : (processRank G).card ≤ #Y) :
    #(RigidTypes Auxiliary.graphTheory G Y) = 2 ^ #Y :=
  maximal_rigid_of_tuple_bound sat (tuple_card_le_rank_card sat) Y room

/-- Exact rigid multiplicity on an uncountable carrier. -/
theorem rigidTypes_card (Y : Type) [Uncountable Y] :
    #(RigidTypes Auxiliary.graphTheory G Y) =
      if (processRank G).card ≤ #Y then 2 ^ #Y else 0 :=
  rigidTypes_card_of_tuple_bound sat (tuple_card_le_rank_card sat) Y

/-- Exact multiplicity up to isomorphism on an uncountable carrier. -/
theorem graphTypes_card (Y : Type) [Uncountable Y] :
    #(GraphTypes Auxiliary.graphTheory G Y) =
      if (processRank G).card ≤ #Y then 2 ^ #Y else 0 :=
  graphTypes_card_of_tuple_bound sat (tuple_card_le_rank_card sat) Y

end Model

/-- Restricting the carrier is equivalent to restricting the cardinality
of the process rank, uniformly for all realized processes. -/
theorem realizedProcessesOn_eq_of_rank (Y : Type) :
    realizedProcessesOn Y = realizedProcesses {δ | δ.card ≤ #Y} := by
  ext p
  constructor
  · rintro ⟨G,sat,rfl⟩
    exact ⟨Y,G,sat,(rank_cards_le sat).1.trans (min_le_left _ _),rfl⟩
  · rintro ⟨V,G,sat,room,rfl⟩
    exact (graphProcess_mem_on_iff sat Y).mpr room

theorem realizedProcessesOfSize_eq_of_rank (κ : Cardinal.{0}) :
    realizedProcessesOfSize κ = realizedProcesses {δ | δ.card ≤ κ} := by
  have eq := realizedProcessesOn_eq_of_rank κ.ord.ToType
  rwa [realizedProcessesOn_eq, mk_ord_toType] at eq

end VCSimpler.FO.TriangleGraph.Wide
