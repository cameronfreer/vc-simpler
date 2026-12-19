module

public import VCSimpler.FO.AuxiliaryGraphPrenex
public import VCSimpler.FO.AuxiliaryGraphHeight
public import TauCeti.ModelTheory.RelationalConfiguration.Complexity
public import TauCeti.ModelTheory.RelationalConfiguration.Separation
public import TauCeti.SetTheory.Cardinal.AlephOne
import Mathlib.Data.ENat.Basic
import Mathlib.ModelTheory.Encoding

/-! # Thinness of the graph model space

The space consists of simple graphs on ℕ, with the topology of finite
adjacency information. The countable height fibres and the agreement
at high levels need no regularity as functions of the presentation.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas Set Ordinal Cardinal
open TauCeti TauCeti.RelationalConfiguration

scoped instance graphRelational : lang.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

scoped instance graphCountable (n : ℕ) : Countable (lang.Relations n) := by
  have : Subsingleton (Rel n) := by
    constructor
    rintro x y
    cases x
    cases y
    rfl
  exact inferInstanceAs (Countable (Rel n))

/-- An actual graph model on the fixed carrier, before quotienting by isomorphism. -/
@[ext] structure NatModel (T : lang.Theory) where
  graph : SimpleGraph ℕ
  satisfies : letI := model graph; ℕ ⊨ T

namespace NatModel

variable {T : lang.Theory}

noncomputable def code (M : NatModel T) : RelationalConfiguration lang ℕ :=
  @ofStructure lang ℕ (model M.graph)

@[simp] theorem decode_code (M : NatModel T) : M.code.toStructure = model M.graph :=
  toStructure_ofStructure _

open Classical in
theorem eval_code (M : NatModel T) (x : Fin 2 → ℕ) :
    M.code.eval (atom adj x) = decide (M.graph.Adj (x 0) (x 1)) :=
  @eval_ofStructure lang ℕ (model M.graph) 2 adj x

noncomputable instance : TopologicalSpace (NatModel T) := TopologicalSpace.induced code inferInstance

theorem code_embedding : Topology.IsEmbedding (code (T := T)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro M N e
  apply NatModel.ext
  ext i j
  have h := congrArg (fun c : RelationalConfiguration lang ℕ => c.eval (atom adj ![i,j])) e
  rw [eval_code, eval_code] at h
  exact decide_eq_decide.mp h

open Classical in
/-- The induced topology uses exactly the adjacency coordinates. -/
theorem continuous_iff_adj {X : Type*} [TopologicalSpace X] {f : X → NatModel T} :
    Continuous f ↔ ∀ i j, Continuous (fun x => decide ((f x).graph.Adj i j)) := by
  rw [code_embedding.isInducing.continuous_iff, RelationalConfiguration.continuous_iff]
  constructor
  · intro h i j
    simpa only [Function.comp_apply, eval_code, Matrix.cons_val_zero, Matrix.cons_val_one]
      using! h (atom adj ![i,j])
  · intro h a
    induction a using Atom.induction_atom with
    | h R v =>
      cases R
      simp only [Function.comp_apply, ← show adj = Rel.adj from rfl, eval_code]
      exact h (v 0) (v 1)

theorem model_equiv_iff {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    Nonempty (@Language.Equiv lang V W (model G) (model H)) ↔ Nonempty (G ≃g H) := by
  let := model G
  let := model H
  constructor
  · rintro ⟨e⟩
    exact ⟨{ toEquiv := e.toEquiv, map_rel_iff' := fun {x y} => e.map_rel adj ![x,y] }⟩
  · rintro ⟨e⟩
    refine ⟨{ toEquiv := e.toEquiv, map_fun' := fun {_} f => (nomatch f), map_rel' := ?_ }⟩
    intro n R v
    cases R
    exact e.map_rel_iff

/-- The induced isomorphism relation is ordinary graph isomorphism. -/
theorem iso_code_iff (M N : NatModel T) :
    isoSetoid lang ℕ M.code N.code ↔ Nonempty (M.graph ≃g N.graph) := by
  rw [isoSetoid_apply, decode_code, decode_code, model_equiv_iff]

/-- Agreement of the empty tuples in the original graph language. -/
def Agree (ξ : Ordinal.{0}) (G H : SimpleGraph ℕ) : Prop :=
  @BFEquiv lang _ ℕ ℕ (model G) (model H) ξ 0 Fin.elim0 Fin.elim0

theorem bf_code_iff (ξ : Ordinal.{0}) (M N : NatModel T) :
    bfEquivSetoid lang ℕ ξ M.code N.code ↔ Agree ξ M.graph N.graph := by
  rw [bfEquivSetoid_apply, decode_code, decode_code]
  rfl

/-- A universal-existential theory gives a Gδ set in the space of all
binary relations on ℕ. -/
theorem isGδ_models (U : lang.Theory)
    (syn : ∀ ⦃σ⦄, σ ∈ U →
      ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ σ = ψ.alls) :
    IsGδ (modelsOfTheory (V := ℕ) U) := by
  have : Countable lang.Symbols := by
    unfold Language.Symbols
    have : ∀ n, Countable (lang.Functions n) := fun _ => inferInstanceAs (Countable Empty)
    infer_instance
  rw [modelsOfTheory_eq_biInter]
  apply IsGδ.iInter
  intro σ
  apply IsGδ.iInter
  intro hσ
  obtain ⟨n, ψ, ex, rfl⟩ := syn hσ
  exact ex.isGδ_modelsOf_toInf_alls

/-- It suffices for the two theories to agree on simple graphs. -/
theorem range_code (U : lang.Theory)
    (same : ∀ G : SimpleGraph ℕ, letI := model G; ℕ ⊨ U ↔ ℕ ⊨ T) :
    range (code (T := T)) = modelsOfTheory simpleAxioms ∩ modelsOfTheory U := by
  ext c
  constructor
  · rintro ⟨M, rfl⟩
    rw [mem_inter_iff, mem_modelsOfTheory, mem_modelsOfTheory, decode_code]
    exact ⟨model_simpleAxioms _, (same _).mpr M.satisfies⟩
  · rintro ⟨simpG, h⟩
    obtain ⟨G, e⟩ := @exists_graph_model ℕ c.toStructure (mem_modelsOfTheory.mp simpG)
    rw [mem_modelsOfTheory, ← e] at h
    refine ⟨⟨G, (same G).mp h⟩, ?_⟩
    change @ofStructure lang ℕ (model G) = c
    rw [e, ofStructure_toStructure]

theorem polish_of_forall_exists (U : lang.Theory)
    (syn : ∀ ⦃σ⦄, σ ∈ U →
      ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ σ = ψ.alls)
    (same : ∀ G : SimpleGraph ℕ, letI := model G; ℕ ⊨ U ↔ ℕ ⊨ T) :
    PolishSpace (NatModel T) := by
  have g : IsGδ (range (code (T := T))) := by
    rw [range_code U same]
    exact (isGδ_models _ (fun _ h => simpleAxioms_forall_exists h)).inter (isGδ_models U syn)
  have := g.polishSpace
  exact code_embedding.toHomeomorph.isClosedEmbedding.polishSpace

/-- Isomorphism types of graph models on ℕ. -/
noncomputable def isomorphism (T : lang.Theory) : Setoid (NatModel T) :=
  (isoSetoid lang ℕ).comap code

abbrev Types (T : lang.Theory) := Quotient (isomorphism T)

noncomputable def isoClass (M : NatModel T) : Types T := Quotient.mk _ M

@[simp] theorem isoClass_eq (M N : NatModel T) :
    M.isoClass = N.isoClass ↔ Nonempty (M.graph ≃g N.graph) :=
  Quotient.eq.trans (iso_code_iff M N)

/-- The assumptions of the counting and matching corollary. Only images
in the isomorphism quotient are required to be countable. Neither the
parameter functions nor the regular set have to be invariant or Borel. -/
structure HeightData (T : lang.Theory) where
  regular : Set (NatModel T)
  height : NatModel T → Ordinal.{0}
  unused : NatModel T → ℕ∞
  exceptional : (isoClass '' regularᶜ).Countable
  small : ∀ M ∈ regular, height M < ω₁
  fibres : ∀ ξ < ω₁, (isoClass '' {M | M ∈ regular ∧ height M = ξ}).Countable
  agree : ∀ ξ < ω₁, ∀ M ∈ regular, ∀ N ∈ regular,
    ξ ≤ height M → ξ ≤ height N → unused M = unused N → Agree ξ M.graph N.graph

namespace HeightData

variable (D : HeightData T)

open Classical in
/-- Choose one presentation per isomorphism class and count exceptional
representatives at height zero. -/
noncomputable def rank (q : Types T) : Ordinal.{0} :=
  if q.out ∈ D.regular then D.height q.out else 0

theorem rank_lt (q : Types T) : D.rank q < ω₁ := by
  unfold rank
  split
  · exact D.small _ ‹_›
  · exact omega_pos 1

theorem rank_fibres (ξ : Ordinal.{0}) (hξ : ξ < ω₁) :
    (D.rank ⁻¹' {ξ}).Countable := by
  apply (D.exceptional.union (D.fibres ξ hξ)).mono
  intro q h
  by_cases r : q.out ∈ D.regular
  · have he : D.rank q = ξ := h
    simp only [rank, r, ↓reduceIte] at he
    exact .inr ⟨q.out, ⟨r, he⟩, Quotient.out_eq q⟩
  · exact .inl ⟨q.out, r, Quotient.out_eq q⟩

include D in
/-- The upper bound on the number of isomorphism types. -/
theorem count_le : #(Types T) ≤ ℵ₁ :=
  mk_le_aleph_one_of_countable_preimage D.rank_lt D.rank_fibres

/-- At a countable cutoff, all exceptional and low presentations together
account for only countably many isomorphism classes. -/
theorem countable_below (ξ : Ordinal.{0}) (hξ : ξ < ω₁) :
    (isoClass '' {M | M ∉ D.regular ∨ D.height M < ξ}).Countable := by
  have c := (Cardinal.countable_Iio_of_lt_omega_one hξ).biUnion
    (fun β hβ => D.fibres β (lt_trans hβ hξ))
  apply (D.exceptional.union c).mono
  rintro _ ⟨M, h, rfl⟩
  by_cases r : M ∈ D.regular
  · exact .inr (mem_iUnion₂.mpr ⟨D.height M, Or.resolve_left h (not_not.mpr r),
      M, ⟨r, rfl⟩, rfl⟩)
  · exact .inl ⟨M, r, rfl⟩

private theorem countable_image_of_refinement {X Y Z : Type*} (s : Set X) (f : X → Y) (g : X → Z)
    (small : (f '' s).Countable)
    (refines : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) : (g '' s).Countable := by
  have := small.to_subtype
  have rep (v : f '' s) : ∃ x ∈ s, f x = v.val := v.property
  choose a ha he using rep
  apply (countable_range (fun v => g (a v))).mono
  rintro _ ⟨x, hx, rfl⟩
  let v : f '' s := ⟨f x, x, hx, rfl⟩
  exact ⟨v, refines _ (ha v) _ hx (he v)⟩

include D in
/-- At each countable depth the low part is controlled by isomorphism,
and on the high part the unused count alone suffices. -/
theorem countable_level (ξ : Ordinal.{0}) (hξ : ξ < ω₁) :
    Countable (Quotient ((bfEquivSetoid lang ℕ ξ).comap
      (Subtype.val : range (code (T := T)) → _))) := by
  let B := (bfEquivSetoid lang ℕ ξ).comap (Subtype.val : range (code (T := T)) → _)
  let level (M : NatModel T) : Quotient B := Quotient.mk B ⟨M.code, mem_range_self M⟩
  let low := {M | M ∉ D.regular ∨ D.height M < ξ}
  let high := {M | M ∈ D.regular ∧ ξ ≤ D.height M}
  have early : (level '' low).Countable := by
    apply countable_image_of_refinement low isoClass level (D.countable_below ξ hξ)
    intro M _ N _ e
    have h : isoSetoid lang ℕ M.code N.code := (iso_code_iff M N).mpr ((isoClass_eq M N).mp e)
    exact Quotient.sound (isoSetoid_le_bfEquivSetoid ξ h)
  have late : (level '' high).Countable := by
    apply countable_image_of_refinement high D.unused level (to_countable _)
    intro M h N k e
    exact Quotient.sound ((bf_code_iff ξ M N).mpr (D.agree ξ hξ M h.1 N k.1 h.2 k.2 e))
  apply countable_univ_iff.mp
  apply (early.union late).mono
  intro q _
  induction q using Quotient.inductionOn with
  | _ c =>
    obtain ⟨_, M, rfl⟩ := c
    by_cases h : M ∈ high
    · exact .inr ⟨M, h, rfl⟩
    · exact .inl ⟨M, or_iff_not_imp_left.mpr (fun r =>
        lt_of_not_ge fun ge => h ⟨not_not.mp r, ge⟩), rfl⟩

include D in
/-- In the ambient space of all binary relations, no Cantor family of
models has pairwise distinct isomorphism types. -/
theorem no_cantor :
    ¬ (isoSetoid lang ℕ).HasCantorAntichainOn (range (code (T := T))) :=
  not_hasCantorAntichainOn_of_countable_bfEquivSetoid D.countable_level

include D in
/-- The corresponding statement for sets closed in the ambient space
of relational presentations needs no prenex hypothesis. -/
theorem thin_presentations (simple : simpleAxioms ⊆ T) :
    (isoSetoid lang ℕ).IsThinOn (modelsOfTheory T) := by
  have eq := range_code (T := T) T (fun _ => Iff.rfl)
  rw [Set.inter_eq_self_of_subset_right (modelsOfTheory_anti simple)] at eq
  rw [← eq]
  exact Setoid.isThinOn_iff_not_hasCantorAntichainOn.mpr D.no_cantor

include D in
theorem thin [PolishSpace (NatModel T)] : (isomorphism T).IsThinOn univ := by
  apply Setoid.isThinOn_iff_not_hasCantorAntichainOn.mpr
  rw [Setoid.hasCantorAntichainOn_iff]
  rintro ⟨f, hf, _, sep⟩
  exact D.no_cantor (Setoid.hasCantorAntichainOn_iff.mpr
    ⟨code ∘ f, code_embedding.continuous.comp hf, fun a => mem_range_self (f a), sep⟩)

include D in
/-- Thinness in the relative topology on graph models. Every nonempty
perfect family contains two distinct isomorphic graphs. -/
theorem perfect_pair [PolishSpace (NatModel T)] {P : Set (NatModel T)}
    (perfect : Perfect P) (nonempty : P.Nonempty) :
    ∃ M ∈ P, ∃ N ∈ P, M ≠ N ∧ Nonempty (M.graph ≃g N.graph) := by
  by_contra fail
  apply Setoid.isThinOn_iff.mp D.thin
  apply Setoid.hasPerfectAntichainOn_iff.mpr
  refine ⟨P, perfect, nonempty, subset_univ _, ?_⟩
  intro M h N k iso
  exact Classical.byContradiction fun ne =>
    fail ⟨M, h, N, k, ne, (iso_code_iff M N).mp iso⟩

end HeightData

end NatModel

end VCSimpler.FO.TriangleGraph

namespace VCSimpler.FO.Auxiliary

open TriangleGraph TriangleGraph.NatModel Cardinal Ordinal FirstOrder FirstOrder.Language

/-- The original graph theory carries its subspace topology from adjacency
coordinates. Its equivalent prenex theory makes this space Polish. -/
instance graphTheory_polish : PolishSpace (NatModel graphTheory) :=
  polish_of_forall_exists prenexGraphTheory (fun _ h => prenexGraphTheory_forall_exists h)
    fun G => @prenexGraphTheory_iff ℕ (HubFormulas.model G)

/-- Lemma 3.13 from the counting and matching conclusions of Corollary 3.11. -/
theorem graphTheory_thin (D : HeightData graphTheory) :
    ¬ (isomorphism graphTheory).HasPerfectAntichainOn Set.univ :=
  Setoid.isThinOn_iff.mp D.thin

theorem graphTheory_perfect_pair (D : HeightData graphTheory) {P : Set (NatModel graphTheory)}
    (perfect : Perfect P) (nonempty : P.Nonempty) :
    ∃ M ∈ P, ∃ N ∈ P, M ≠ N ∧ Nonempty (M.graph ≃g N.graph) :=
  D.perfect_pair perfect nonempty

theorem graphTheory_count_le (D : HeightData graphTheory) :
    #(NatModel.Types graphTheory) ≤ ℵ₁ :=
  D.count_le

/-- Unused centers are the decoded elements belonging to none of the
order, node or vertex sorts. On ℕ their cardinality is finite or ℵ₀. -/
noncomputable def unusedCount {V : Type} (G : SimpleGraph V) : ℕ∞ :=
  letI := T2.decode lang G
  {x : {a // Owner G a} | ∀ s, ¬ InSort s x}.encard

open scoped Classical in
def InfiniteSystemHeight (M : Type) [lang.Structure M] (ξ : Ordinal.{0}) : Prop :=
  ∃ (l : Laws M) (c : l.order.Cofinal) (p : ℕ → M) (h : MarkedPath p),
    Infinite (Survival.Point l p) ∧ (Survival.system (l := l) c h).IsHeight ξ

/-- The marked path in the decoded center structure has infinitely many
surviving points, and its system stops at the specified height. -/
def InfiniteSystemAt {V : Type} (G : SimpleGraph V) (ξ : Ordinal.{0}) : Prop :=
  letI := T2.decode lang G
  InfiniteSystemHeight {a // Owner G a} ξ

theorem InfiniteSystemAt.graphHeight {V : Type} {G : SimpleGraph V} {ξ : Ordinal.{0}}
    (h : InfiniteSystemAt G ξ) : GraphHeight G ξ := by
  let := T2.decode lang G
  obtain ⟨l, c, p, path, _, hξ⟩ := h
  exact ⟨l, c, p, path, hξ⟩

open scoped Classical in
theorem InfiniteSystemHeight.map {M N : Type} [lang.Structure M] [lang.Structure N]
    {ξ : Ordinal.{0}} (f : M ≃[lang] N) (l : Laws N) (a : InfiniteSystemHeight M ξ) :
    InfiniteSystemHeight N ξ := by
  obtain ⟨k, c, p, hp, inf, ht⟩ := a
  have d := Survival.Transport.cofinal f (l := k.order) l.order c
  have hq := Survival.Transport.path f hp
  obtain ⟨u⟩ := Survival.Transport.system_isomorphic (L := k) (K := l) f c d hp hq
  exact ⟨l, d, _, hq, Infinite.of_injective _ u.toEquiv.injective, (u.isHeight_iff _).mpr ht⟩

section Transport

variable {V W : Type} [Countable V] [Countable W] {G : SimpleGraph V} {H : SimpleGraph W}
  (e : G ≃g H) (g : letI := HubFormulas.model G; V ⊨ graphTheory)
  (h : letI := HubFormulas.model H; W ⊨ graphTheory)

include e g h

/-- The number used to group high graphs is preserved under isomorphisms. -/
theorem unusedCount_eq : unusedCount G = unusedCount H := by
  let := T2.decode lang G
  let := T2.decode lang H
  obtain ⟨f⟩ := (graph_iso_iff G H g h).mp ⟨e⟩
  apply Set.encard_congr
  apply f.toEquiv.subtypeEquiv
  intro x
  exact forall_congr' fun s => not_congr (Survival.Transport.unary f s.symbol x).symm

/-- Passing to another presentation transports the whole system,
including infinitude of its set of surviving points. -/
theorem InfiniteSystemAt.map {ξ : Ordinal.{0}} (a : InfiniteSystemAt G ξ) :
    InfiniteSystemAt H ξ := by
  let := T2.decode lang G
  let := T2.decode lang H
  obtain ⟨f⟩ := (graph_iso_iff G H g h).mp ⟨e⟩
  exact InfiniteSystemHeight.map f ((model_iff _).mp (TriangleGraph.decode_model theory H h).1) a

end Transport

/-- Corollary 3.11 stated using the graph's own decoded system and unused
centers. In particular, finite systems are included among the exceptions. -/
structure CountingAndMatching : Prop where
  exceptional : (isoClass '' {M : NatModel graphTheory |
    ¬ ∃ ξ, InfiniteSystemAt M.graph ξ}).Countable
  fibres : ∀ ξ < ω₁, (isoClass '' {M : NatModel graphTheory |
    InfiniteSystemAt M.graph ξ}).Countable
  agree : ∀ ξ < ω₁, ∀ (M N : NatModel graphTheory) (α β : Ordinal.{0}),
    InfiniteSystemAt M.graph α → InfiniteSystemAt N.graph β → ξ ≤ α → ξ ≤ β →
    unusedCount M.graph = unusedCount N.graph → Agree ξ M.graph N.graph

namespace CountingAndMatching

/-- The only choice needed is a value for the height off the regular set.
On that set the height is unique and countable by the deletion theorem. -/
noncomputable def data (h : CountingAndMatching) : HeightData graphTheory := by
  classical
  let R := {M : NatModel graphTheory | ∃ ξ, InfiniteSystemAt M.graph ξ}
  let ht (M : NatModel graphTheory) :=
    if r : ∃ ξ, InfiniteSystemAt M.graph ξ then r.choose else 0
  have spec (M) (r : M ∈ R) : InfiniteSystemAt M.graph (ht M) := by
    unfold ht
    change ∃ ξ, InfiniteSystemAt M.graph ξ at r
    rw [dite_eq_left r]
    exact Exists.choose_spec r
  refine ⟨R, ht, fun M => unusedCount M.graph, h.exceptional,
    fun M r => (spec M r).graphHeight.countable, ?_, ?_⟩
  · intro ξ lt
    apply (h.fibres ξ lt).mono
    rintro _ ⟨M, ⟨m, e⟩, rfl⟩
    exact ⟨M, e ▸ spec M m, rfl⟩
  · intro ξ lt M m N n
    exact h.agree ξ lt M N _ _ (spec M m) (spec N n)

theorem thin (h : CountingAndMatching) :
    ¬ (isomorphism graphTheory).HasPerfectAntichainOn Set.univ :=
  graphTheory_thin h.data

theorem thin_presentations (h : CountingAndMatching) :
    (TauCeti.RelationalConfiguration.isoSetoid HubFormulas.lang ℕ).IsThinOn
      (TauCeti.RelationalConfiguration.modelsOfTheory graphTheory) :=
  h.data.thin_presentations (fun _ h => .inl (.inl (.inl h)))

theorem perfect_pair (h : CountingAndMatching) {P : Set (NatModel graphTheory)}
    (perfect : Perfect P) (nonempty : P.Nonempty) :
    ∃ M ∈ P, ∃ N ∈ P, M ≠ N ∧ Nonempty (M.graph ≃g N.graph) :=
  graphTheory_perfect_pair h.data perfect nonempty

theorem count_le (h : CountingAndMatching) : #(NatModel.Types graphTheory) ≤ ℵ₁ :=
  graphTheory_count_le h.data

end CountingAndMatching

/-- Every countable graph model is represented in the space used above.
There are no additional finite models, since the decoded order is infinite. -/
theorem graphTheory_on_nat {V : Type} [Countable V] (G : SimpleGraph V)
    (h : letI := HubFormulas.model G; V ⊨ graphTheory) :
    ∃ M : NatModel graphTheory, Nonempty (G ≃g M.graph) := by
  have := (graph_partition G h).centers
  have : Infinite V := Infinite.of_injective (Subtype.val : {a // Owner G a} → V)
    Subtype.val_injective
  obtain ⟨e⟩ : Nonempty (ℕ ≃ V) := nonempty_equiv_of_countable
  let H := G.comap e
  let f : H ≃g G := SimpleGraph.Iso.comap e G
  let := HubFormulas.model G
  let := HubFormulas.model H
  obtain ⟨i⟩ := (model_equiv_iff H G).mpr ⟨f⟩
  exact ⟨⟨H, (StrongHomClass.elementarilyEquivalent i).theory_model_iff.mpr h⟩, ⟨f.symm⟩⟩

/-- The bound applies even when the graphs in the family have different
countable vertex types. -/
theorem graphTheory_count_family_le (D : HeightData graphTheory)
    {ι : Type*} (V : ι → Type) [∀ i, Countable (V i)] (G : ∀ i, SimpleGraph (V i))
    (sat : ∀ i, letI := HubFormulas.model (G i); V i ⊨ graphTheory)
    (sep : ∀ i j, Nonempty (G i ≃g G j) → i = j) : #ι ≤ ℵ₁ := by
  choose M hM using fun i => graphTheory_on_nat (G i) (sat i)
  have inj : Function.Injective (fun i => (M i).isoClass) := by
    intro i j e
    obtain ⟨a⟩ := hM i
    obtain ⟨b⟩ := hM j
    obtain ⟨f⟩ := (isoClass_eq _ _).mp e
    exact sep i j ⟨(a.trans f).trans b.symm⟩
  exact Cardinal.lift_le_aleph_one.mp ((Cardinal.lift_mk_le_lift_mk_of_injective inj).trans
    (Cardinal.lift_le_aleph_one.mpr D.count_le))

/-- The realization part of Lemma 3.12 suffices for the lower bound,
since deletion heights are invariant under ordinary graph isomorphisms. -/
theorem graphTheory_count_ge_of_realized
    (realized : ∀ ξ < ω₁, ∃ M : NatModel graphTheory, GraphHeight M.graph ξ) :
    ℵ₁ ≤ #(NatModel.Types graphTheory) := by
  let I := Set.Iio (ω₁ : Ordinal.{0})
  choose M hM using fun ξ : I => realized ξ.val ξ.property
  have inj : Function.Injective (fun ξ => (M ξ).isoClass) := by
    intro ξ η e
    obtain ⟨f⟩ := (isoClass_eq _ _).mp e
    exact Subtype.ext (((hM ξ).map f (M ξ).satisfies (M η).satisfies).unique (hM η))
  have bound := Cardinal.lift_mk_le_lift_mk_of_injective inj
  simpa [I, Ordinal.cardinalMk_Iio] using bound

/-- Combining the counting and matching corollary with height realization
gives both assertions concerning the graph spectrum. -/
theorem CountingAndMatching.spectrum (h : CountingAndMatching)
    (realized : ∀ ξ < ω₁, ∃ M : NatModel graphTheory, GraphHeight M.graph ξ) :
    #(NatModel.Types graphTheory) = ℵ₁ ∧
      ¬ (isomorphism graphTheory).HasPerfectAntichainOn Set.univ :=
  ⟨le_antisymm h.count_le (graphTheory_count_ge_of_realized realized), h.thin⟩

end VCSimpler.FO.Auxiliary
