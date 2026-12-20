module

public import VCSimpler.FO.SmallSpectrum
public import VCSimpler.FO.FaceCarrier
public import VCSimpler.FO.WideMultiplicityBounds
import TauCeti.ModelTheory.BackAndForth.Karp

/-! # Reducing a graph process to a smaller carrier

At any stabilizing depth, the number of realized tuple classes in each
finite arity characterizes which infinite carriers can realize the process.
The closure construction keeps any prescribed set of vertices of the
allowed size and works also for singular cardinals.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal Cardinal TauCeti

variable {V W : Type} {κ : Cardinal.{0}} {δ : Ordinal.{0}}

private theorem union_bound {ι : Type} {f : ι → Set V} (inf : ℵ₀ ≤ κ)
    (hi : #ι ≤ κ) (hf : ∀ i, #(f i) ≤ κ) : #(⋃ i, f i) ≤ κ :=
  (mk_iUnion_le f).trans (Cardinal.mul_le_of_le inf hi (ciSup_le' hf))

private theorem tuples_bound (inf : ℵ₀ ≤ κ) (size : #V ≤ κ) (n : ℕ) :
    #(Fin n → V) ≤ κ := by
  rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_fin]
  exact power_nat_le_max.trans (max_le size inf)

/-- Close a set under one-point matches at depth `δ`. Representatives
are chosen separately over each exact prefix. -/
theorem small_induced_of_tuple_card_le (G : SimpleGraph V) (inf : ℵ₀ ≤ κ)
    (few : letI := model G
           ∀ n : ℕ, #(Quotient (bfTupleSetoid lang (fun _ : Unit => V) δ n)) ≤ κ)
    {A : Set V} (size : #A ≤ κ) :
    letI := model G
    ∃ S : Set V, #S ≤ κ ∧ A ⊆ S ∧
      ∀ n (b : Fin n → S) (x : V), ∃ y : S, BFEquiv (L := lang) δ (n+1)
        (Fin.snoc (Subtype.val ∘ b) x) (Fin.snoc (Subtype.val ∘ b) y.val) := by
  let := model G
  have representatives (n : ℕ) (a : Fin n → V) :
      ∃ W : Set V, #W ≤ κ ∧ ∀ x : V, ∃ y ∈ W,
        BFEquiv (L := lang) δ (n+1) (Fin.snoc a x) (Fin.snoc a y) := by
    let code (x : V) := Quotient.mk
      (bfTupleSetoid lang (fun _ : Unit => V) δ (n+1)) ⟨(), Fin.snoc a x⟩
    choose rep eq using fun q : Set.range code => q.property
    have bound := (mk_set_le (Set.range code)).trans (few (n+1))
    refine ⟨Set.range rep, mk_range_le.trans bound, fun x => ?_⟩
    let q : Set.range code := ⟨code x, Set.mem_range_self x⟩
    exact ⟨rep q, Set.mem_range_self q, bfTupleSetoid_apply.mp (Quotient.exact (eq q).symm)⟩
  choose W bound witness using representatives
  let step (s : Set V) := s ∪ ⋃ n : ℕ, ⋃ b : Fin n → s, W n (Subtype.val ∘ b)
  let stage : ℕ → Set V := Nat.rec A (fun _ s => step s)
  have mono : Monotone stage := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have nat : #ℕ ≤ κ := mk_nat.trans_le inf
  have small (m : ℕ) : #↥(stage m) ≤ κ := by
    induction m with
    | zero => exact size
    | succ m ih =>
      refine (mk_union_le _ _).trans (Cardinal.add_le_of_le inf ih ?_)
      exact union_bound inf nat fun n => union_bound inf (tuples_bound inf ih n)
        fun b => bound n (Subtype.val ∘ b)
  refine ⟨⋃ m, stage m, union_bound inf nat small, Set.subset_iUnion stage 0, ?_⟩
  intro n b x
  -- A finite prefix belongs to a single stage, even for singular κ.
  choose k hk using fun i => Set.mem_iUnion.mp (b i).property
  obtain ⟨m, hm⟩ := (Set.finite_range k).bddAbove
  let a : Fin n → stage m := fun i => ⟨(b i).val, mono (hm (Set.mem_range_self i)) (hk i)⟩
  obtain ⟨y, hy, matchy⟩ := witness n (Subtype.val ∘ a) x
  have mem : y ∈ stage (m+1) := .inr (Set.mem_iUnion_of_mem n (Set.mem_iUnion_of_mem a hy))
  exact ⟨⟨y, Set.mem_iUnion_of_mem (m+1) mem⟩, matchy⟩

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- At a stabilizing depth the closure induces a model in the same Scott class. -/
theorem induced_representative_of_tuple_card_le
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (inf : ℵ₀ ≤ κ) (low : processRank G ≤ δ)
    (few : letI := model G
           ∀ n : ℕ, #(Quotient (bfTupleSetoid lang (fun _ : Unit => V) δ n)) ≤ κ)
    {A : Set V} (size : #A ≤ κ) :
    ∃ S : Set V, #S ≤ κ ∧ A ⊆ S ∧ GraphClass Auxiliary.graphTheory G (G.induce S) := by
  let := model G
  obtain ⟨S,small,sub,closed⟩ := small_induced_of_tuple_card_le G inf few size
  let := model (G.induce S)
  have p := potential_induce low S closed
  have h := potentialIso_iff_bfEquiv_all.mp p ω
  exact ⟨S,small,sub,h.elementarilyEquivalent.theory_model_iff.mpr sat,p⟩

/-- Any representative bounds the tuple classes at every depth. -/
theorem tuple_card_le_of_graphClass (c : GraphClass Auxiliary.graphTheory G H)
    (δ : Ordinal.{0}) (n : ℕ) :
    letI := model G
    #(Quotient (bfTupleSetoid lang (fun _ : Unit => V) δ n)) ≤ #W := by
  let := model G
  let := model H
  let _ := (Auxiliary.graph_partition H c.1).centers
  have inf : ℵ₀ ≤ #W := (aleph0_le_mk {x // Owner H x}).trans (mk_subtype_le _)
  let Q := Quotient (bfTupleSetoid lang (fun _ : Unit => V) δ n)
  obtain ⟨S,sys⟩ := c.2.symm.exists_isTupleBFSystem
  choose b hb using fun q : Q => sys.exists_snd_mem q.out.2
  refine le_trans (mk_le_of_injective (f := b) ?_) (tuples_bound inf le_rfl n)
  intro p q eq
  have hp := sys.bfEquiv δ (hb p)
  rw [eq] at hp
  rw [← Quotient.out_eq p,← Quotient.out_eq q]
  exact Quotient.sound (bfTupleSetoid_apply.mpr (hp.trans (sys.bfEquiv δ (hb q)).symm))

/-- A single stabilizing depth suffices to test realizability on any infinite carrier. -/
theorem graphProcess_mem_on_iff_tuple_card_le (Y : Type) [Infinite Y]
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory) (low : processRank G ≤ δ) :
    graphProcess G ∈ realizedProcessesOn Y ↔
      letI := model G
      ∀ n : ℕ, #(Quotient (bfTupleSetoid lang (fun _ : Unit => V) δ n)) ≤ #Y := by
  constructor
  · rintro ⟨H,t,eq⟩
    exact tuple_card_le_of_graphClass ((graphProcess_eq_iff t).mp eq) δ
  · intro few
    obtain ⟨S,small,_,c⟩ := induced_representative_of_tuple_card_le sat (aleph0_le_mk Y)
      low few (A := ∅) (by simp)
    exact realizedProcessesOn_mono small ⟨_,c.1,(graphProcess_eq_iff c.1).mpr c⟩

/-- The graph class has a representative on a vertex type exactly when
the specified process occurs there. -/
theorem graphTypes_nonempty_iff_mem_on (G : SimpleGraph V) (Y : Type) :
    Nonempty (GraphTypes Auxiliary.graphTheory G Y) ↔ graphProcess G ∈ realizedProcessesOn Y := by
  constructor
  · rintro ⟨q⟩
    have c := q.out.property
    exact ⟨_,c.1,(graphProcess_eq_iff c.1).mpr c⟩
  · rintro ⟨H,t,eq⟩
    exact ⟨Quotient.mk _ ⟨H,(graphProcess_eq_iff t).mp eq⟩⟩

variable (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
  (few : letI := model G
         ∀ n : ℕ, #(Quotient (bfTupleSetoid lang (fun _ : Unit => V)
           (processRank G) n)) ≤ (processRank G).card)

include sat few

/-- The minimum is attained inside the given model, retaining any
prescribed set of at most that size. -/
theorem minimum_induced_of_tuple_bound {A : Set V} (size : #A ≤ (processRank G).card) :
    ∃ S : Set V, #S = (processRank G).card ∧ A ⊆ S ∧
      GraphClass Auxiliary.graphTheory G (G.induce S) := by
  have inf := Ordinal.aleph0_le_card.mpr (omega_le_processRank G sat)
  obtain ⟨S,small,sub,c⟩ := induced_representative_of_tuple_card_le sat inf le_rfl few size
  have lower := (rank_cards_le c.1).1.trans (min_le_left _ _)
  rw [processRank_eq_of_class c] at lower
  exact ⟨S,le_antisymm small lower,sub,c⟩

/-- Exact criterion for a fixed process to occur on a given carrier. -/
theorem graphProcess_mem_on_iff_of_tuple_bound (Y : Type) :
    graphProcess G ∈ realizedProcessesOn Y ↔ (processRank G).card ≤ #Y := by
  constructor
  · rintro ⟨H,t,eq⟩
    have rank : processRank H = processRank G := congrArg Sigma.fst eq
    rw [← rank]
    exact (rank_cards_le t).1.trans (min_le_left _ _)
  · intro room
    obtain ⟨S,card,_,c⟩ := minimum_induced_of_tuple_bound sat few (A := ∅) (by simp)
    exact realizedProcessesOn_mono (card.trans_le room) ⟨_,c.1,(graphProcess_eq_iff c.1).mpr c⟩

/-- The spectrum of carrier sizes of the process is the final interval
starting at the cardinality of its rank. -/
theorem graphProcess_mem_size_iff_of_tuple_bound (κ : Cardinal.{0}) :
    graphProcess G ∈ realizedProcessesOfSize κ ↔ (processRank G).card ≤ κ := by
  have h := graphProcess_mem_on_iff_of_tuple_bound sat few κ.ord.ToType
  rwa [realizedProcessesOn_eq,mk_ord_toType] at h

theorem graphTypes_nonempty_iff_of_tuple_bound (Y : Type) :
    Nonempty (GraphTypes Auxiliary.graphTheory G Y) ↔ (processRank G).card ≤ #Y :=
  (graphTypes_nonempty_iff_mem_on G Y).trans (graphProcess_mem_on_iff_of_tuple_bound sat few Y)

/-- On each sufficiently large uncountable carrier, the maximum is
attained by rigid realizations of this very process. -/
theorem maximal_rigid_of_tuple_bound (Y : Type) [Uncountable Y]
    (room : (processRank G).card ≤ #Y) :
    #(RigidTypes Auxiliary.graphTheory G Y) = 2 ^ #Y :=
  Auxiliary.maximal_rigid_of_represented G
    ((graphTypes_nonempty_iff_of_tuple_bound sat few Y).mpr room)

/-- Exact rigid multiplicity, including the zero case below the minimum. -/
theorem rigidTypes_card_of_tuple_bound (Y : Type) [Uncountable Y] :
    #(RigidTypes Auxiliary.graphTheory G Y) =
      if (processRank G).card ≤ #Y then 2 ^ #Y else 0 := by
  split
  · rename_i room
    exact maximal_rigid_of_tuple_bound sat few Y room
  · rename_i small
    exact mk_eq_zero_iff.mpr ⟨fun q =>
      small ((graphTypes_nonempty_iff_of_tuple_bound sat few Y).mp ⟨q.val⟩)⟩

/-- The same formula counts all realizations up to graph isomorphism. -/
theorem graphTypes_card_of_tuple_bound (Y : Type) [Uncountable Y] :
    #(GraphTypes Auxiliary.graphTheory G Y) =
      if (processRank G).card ≤ #Y then 2 ^ #Y else 0 :=
  (Auxiliary.rigid_scott_spectrum G Y).symm.trans (rigidTypes_card_of_tuple_bound sat few Y)

end VCSimpler.FO.TriangleGraph.Wide
