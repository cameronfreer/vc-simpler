module

public import VCSimpler.FO.TriangleThinness
public import TauCeti.ModelTheory.BackAndForth.Equivalence
import TauCeti.ModelTheory.BackAndForth.Karp

/-! # Countable induced subgraphs reflecting back-and-forth equivalence -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti

variable {V : Type} {δ : Ordinal.{0}}

/-- Choose a representative over the given prefix, so only the last entry can change. -/
private theorem extension_witnesses [lang.Structure V] (β : Ordinal.{0}) (n : ℕ)
    (small : Countable (Quotient (bfTupleSetoid lang (fun _ : Unit => V) β (n + 1))))
    (a : Fin n → V) :
    ∃ W : Set V, W.Countable ∧ ∀ x : V, ∃ y ∈ W,
      BFEquiv (L := lang) β (n + 1) (Fin.snoc a x) (Fin.snoc a y) := by
  let code (x : V) :=
    Quotient.mk (bfTupleSetoid lang (fun _ : Unit => V) β (n + 1)) ⟨(), Fin.snoc a x⟩
  choose rep eq using fun q : Set.range code => q.property
  refine ⟨Set.range rep, Set.countable_range _, fun x => ?_⟩
  let q : Set.range code := ⟨code x, Set.mem_range_self x⟩
  refine ⟨rep q, Set.mem_range_self q, ?_⟩
  exact bfTupleSetoid_apply.mp (Quotient.exact (eq q).symm)

/-- Close a countable set under one-point extension witnesses at every smaller depth. -/
private theorem countable_bf_closure [lang.Structure V] (hδ : δ < ω₁)
    (small : ∀ β < δ, ∀ n, Countable (Quotient (bfTupleSetoid lang (fun _ : Unit => V) β n)))
    {A : Set V} (hA : A.Countable) :
    ∃ S : Set V, S.Countable ∧ A ⊆ S ∧
      ∀ β < δ, ∀ n (b : Fin n → S) (x : V), ∃ y : S,
        BFEquiv (L := lang) β (n + 1) (Fin.snoc (Subtype.val ∘ b) x)
          (Fin.snoc (Subtype.val ∘ b) y.val) := by
  have : Countable (Set.Iio δ) := (Cardinal.countable_Iio_of_lt_omega_one hδ).to_subtype
  choose W count witness using fun (β : Set.Iio δ) (n : ℕ) (a : Fin n → V) =>
    extension_witnesses β.val n (small β.val β.property (n + 1)) a
  let step (s : Set V) := s ∪ ⋃ β : Set.Iio δ, ⋃ n : ℕ, ⋃ b : Fin n → s,
    W β n (Subtype.val ∘ b)
  let stage : ℕ → Set V := Nat.rec A (fun _ s => step s)
  have mono : Monotone stage := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have few (m : ℕ) : (stage m).Countable := by
    induction m with
    | zero => exact hA
    | succ m ih =>
      have := ih.to_subtype
      exact ih.union (Set.countable_iUnion fun β => Set.countable_iUnion fun n =>
        Set.countable_iUnion fun b => count β n (Subtype.val ∘ b))
  refine ⟨⋃ m, stage m, Set.countable_iUnion few, Set.subset_iUnion stage 0, ?_⟩
  intro β hβ n b x
  -- All coordinates already belong to one stage, including for the empty tuple.
  choose k hk using fun i => Set.mem_iUnion.mp (b i).property
  obtain ⟨m, hm⟩ := (Set.finite_range k).bddAbove
  let a : Fin n → stage m := fun i => ⟨(b i).val, mono (hm (Set.mem_range_self i)) (hk i)⟩
  obtain ⟨y, hy, matchy⟩ := witness ⟨β, hβ⟩ n (Subtype.val ∘ a) x
  have mem : y ∈ stage (m + 1) :=
    .inr (Set.mem_iUnion_of_mem ⟨β, hβ⟩ (Set.mem_iUnion_of_mem n (Set.mem_iUnion_of_mem a hy)))
  exact ⟨⟨y, Set.mem_iUnion_of_mem (m + 1) mem⟩, matchy⟩

/-- Any countable set is contained in a countable induced subgraph whose tuples
agree with their images in the ambient graph through depth `δ`. -/
theorem graph_reflection_set (G : SimpleGraph V) {δ : Ordinal.{0}} (hδ : δ < ω₁)
    (small : letI := model G
             ∀ β < δ, ∀ n, Countable (Quotient (bfTupleSetoid lang (fun _ : Unit => V) β n)))
    {A : Set V} (hA : A.Countable) :
    letI := model G
    ∃ S : Set V, S.Countable ∧ A ⊆ S ∧
      letI := model (G.induce S)
      ∀ n (b : Fin n → S), BFEquiv (L := lang) δ n (Subtype.val ∘ b) b := by
  let := model G
  obtain ⟨S, count, sub, closed⟩ := countable_bf_closure hδ small hA
  let := model (G.induce S)
  refine ⟨S, count, sub, ?_⟩
  suffices agree : ∀ ξ ≤ δ, ∀ n (b : Fin n → S),
      BFEquiv (L := lang) ξ n (Subtype.val ∘ b) b from agree δ le_rfl
  intro ξ
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    intro _ n b
    rw [BFEquiv.zero, sameAtomicType_iff]
    refine ⟨fun _ _ => Subtype.val_injective.eq_iff, ?_⟩
    rintro _ ⟨⟩ _
    exact Iff.rfl
  | add_one β ih =>
    intro le n b
    have lt : β < δ := (Order.lt_add_one_iff.mpr le_rfl).trans_le le
    have extend (y : S) : BFEquiv (L := lang) β (n + 1)
        (Fin.snoc (Subtype.val ∘ b) y.val) (Fin.snoc b y) := by
      simpa only [Fin.comp_snoc] using ih lt.le (n + 1) (Fin.snoc b y)
    refine (BFEquiv.add_one β _ _).mpr ⟨ih lt.le n b, ?_, fun y => ⟨y.val, extend y⟩⟩
    intro x
    obtain ⟨y, hy⟩ := closed β lt n b x
    exact ⟨y, hy.trans (extend y)⟩
  | limit ξ hξ ih =>
    intro le n b
    exact (BFEquiv.limit hξ _ _).mpr fun β hβ => ih β hβ (hβ.le.trans le) n b

/-- Reflect a specified tuple into a countably infinite induced model of the graph theory. -/
theorem graph_reflection (G : SimpleGraph V) {δ : Ordinal.{0}} (hω : ω ≤ δ) (hδ : δ < ω₁)
    (small : letI := model G
             ∀ β < δ, ∀ n, Countable (Quotient (bfTupleSetoid lang (fun _ : Unit => V) β n)))
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    {n : ℕ} (a : Fin n → V) :
    letI := model G
    ∃ (S : Set V) (b : Fin n → S), Countable S ∧ Infinite S ∧ Subtype.val ∘ b = a ∧
      letI := model (G.induce S)
      S ⊨ Auxiliary.graphTheory ∧ BFEquiv (L := lang) δ n a b := by
  let := model G
  obtain ⟨S, count, sub, agree⟩ := graph_reflection_set G hδ small (Set.countable_range a)
  let := model (G.induce S)
  have empty := (agree 0 Fin.elim0).mono hω
  rw [Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → S)) (Fin.elim0 : Fin 0 → V)] at empty
  have satS : S ⊨ Auxiliary.graphTheory := empty.elementarilyEquivalent.theory_model_iff.mp sat
  have := (Auxiliary.graph_partition (G.induce S) satS).centers
  have inf : Infinite S := Infinite.of_injective
    (Subtype.val : {x // Owner (G.induce S) x} → S) Subtype.val_injective
  let b : Fin n → S := fun i => ⟨a i, sub (Set.mem_range_self i)⟩
  exact ⟨S, b, count.to_subtype, inf, rfl, satS, agree n b⟩

end VCSimpler.FO.TriangleGraph.Wide
