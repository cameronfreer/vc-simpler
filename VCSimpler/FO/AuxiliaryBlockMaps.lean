module

public import VCSimpler.FO.AuxiliaryMapWeights
public import VCSimpler.FO.AuxiliaryUniversal

/-! # The block clauses of S4 in the auxiliary language

Work with n listed defined inputs, padding a nonempty family by
repetition. For every such light family the map carries the edges on
the union of their vertices onto the edges on the union of their
images, with injectivity and preservation of the full row table.
The tests for extra edges use only lists of existing positions.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

variable {M α β : Type} [lang.Structure M] {n k : ℕ}

abbrev Family (n k : ℕ) (α : Type) := Fin n → Fin k → α
abbrev Pick (n k : ℕ) := Fin k → Fin n × Fin k

namespace Family

def select (x : Family n k α) (f : Pick n k) : Fin k → α :=
  Function.uncurry x ∘ f

def supported (x : Family n k α) (a : Fin k → α) : Prop :=
  Set.range a ⊆ Set.range (Function.uncurry x)

theorem supported_iff (x : Family n k α) (a : Fin k → α) :
    supported x a ↔ ∃ f, select x f = a := by
  constructor
  · intro h
    choose f hf using (show ∀ i, ∃ p, Function.uncurry x p = a i from
      fun i => h (Set.mem_range_self _))
    exact ⟨f, funext hf⟩
  · rintro ⟨f,rfl⟩ i ⟨p,rfl⟩
    exact ⟨f p,rfl⟩

def pad [NeZero n] (y : Family n k α) : Family (n+1) k α :=
  fun r => y (Fin.cases 0 id r)

theorem pad_zero [NeZero n] (y : Family n k α) : pad y 0 = y 0 := rfl

theorem pad_range [NeZero n] (y : Family n k α) : Set.range (pad y) = Set.range y := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨Fin.cases 0 id i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.succ, by simp [pad]⟩

end Family

variable [NeZero n]

/-- Equality of the supports of the outputs forces equality of input
supports. A single test on positions zero and i suffices. -/
def BlockTransport (n : ℕ) [NeZero n] (z t : M)
    (a : Family n (width n) M) (y : Family n (width (n+1)) M) : Prop :=
  (∀ f, MapClause.EdgeAt n (Family.select a f) t →
    ∃ g, transfer n z (Family.select a f) (Family.select y g)) ∧
  (∀ g, MapClause.EdgeAt (n+1) (Family.select y g) t →
    ∃ f, transfer n z (Family.select a f) (Family.select y g)) ∧
  ∀ i, Set.range (y 0) = Set.range (y i) → Set.range (a 0) = Set.range (a i)

def MapBlockLaws (n : ℕ) [NeZero n] (M : Type) [lang.Structure M] : Prop :=
  ∀ (z t s : M) (a : Family n (width n) M) (y : Family n (width (n+1)) M),
    Threshold 0 s → Threshold 1 t →
    (∀ r, DefinedTransfer n z (a r) (y r)) →
    (∀ i j : Fin n × Fin (width n), Function.uncurry a i ≠ Function.uncurry a j →
      Weight (n-1) (Function.uncurry a i) (Function.uncurry a j) s) →
    BlockTransport n z t a y ∧ ∀ u v, Row n a u v ↔ Row (n+1) (Family.pad y) u v

namespace BlockClause

private theorem inf_qf [Finite β] {f : β → lang.Formula α}
    (h : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  simp only [Formula.iInf, BoundedFormula.iInf, List.foldr_map]
  apply List.foldrRecOn
  · exact BoundedFormula.IsQF.top
  · exact fun _ ih i _ => (h i).inf ih

private theorem sup_qf [Finite β] {f : β → lang.Formula α}
    (h : ∀ i, (f i).IsQF) : (Formula.iSup f).IsQF := by
  simp only [Formula.iSup, BoundedFormula.iSup, List.foldr_map]
  apply List.foldrRecOn
  · exact BoundedFormula.isQF_bot
  · exact fun _ ih i _ => (h i).sup ih

noncomputable def sub (a b : Fin k → α) : lang.Formula α :=
  Formula.iInf fun i => Formula.iSup fun j => Term.equal (.var (a i)) (.var (b j))

noncomputable def same (a b : Fin k → α) : lang.Formula α := sub a b ⊓ sub b a

theorem sub_qf (a b : Fin k → α) : (sub a b).IsQF :=
  inf_qf fun _ => sup_qf fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF

theorem same_qf (a b : Fin k → α) : (same a b).IsQF :=
  (sub_qf ..).inf (sub_qf ..)

theorem realize_sub (w : α → M) (a b : Fin k → α) :
    (sub a b).Realize w ↔ Set.range (w ∘ a) ⊆ Set.range (w ∘ b) := by
  simp only [sub,Formula.realize_iInf,Formula.realize_iSup,Formula.realize_equal,Term.realize_var]
  constructor
  · rintro h _ ⟨i,rfl⟩
    obtain ⟨j,e⟩ := h i
    exact ⟨j,e.symm⟩
  · intro h i
    obtain ⟨j,e⟩ := h (Set.mem_range_self i)
    exact ⟨j,e.symm⟩

theorem realize_same (w : α → M) (a b : Fin k → α) :
    (same a b).Realize w ↔ Set.range (w ∘ a) = Set.range (w ∘ b) := by
  rw [same,Formula.realize_inf,realize_sub,realize_sub]
  exact ⟨fun h => Set.Subset.antisymm h.1 h.2,fun e => ⟨e.le,e.ge⟩⟩

variable (n : ℕ) [NeZero n] (z t : α) (a : Family n (width n) α) (y : Family n (width (n+1)) α)

noncomputable def transport : lang.Formula α :=
  (Formula.iInf fun f => MapClause.edge n (Family.select a f) t ⟹
    Formula.iSup fun g => MapClause.atom n z (Family.select a f) (Family.select y g)) ⊓
  ((Formula.iInf fun g => MapClause.edge (n+1) (Family.select y g) t ⟹
    Formula.iSup fun f => MapClause.atom n z (Family.select a f) (Family.select y g)) ⊓
  Formula.iInf fun i => same (y 0) (y i) ⟹ same (a 0) (a i))

theorem transport_qf : (transport n z t a y).IsQF := by
  unfold transport
  exact (inf_qf fun _ => (MapClause.edge_qf ..).imp (sup_qf fun _ => MapClause.atom_qf ..)).inf
    ((inf_qf fun _ => (MapClause.edge_qf ..).imp (sup_qf fun _ => MapClause.atom_qf ..)).inf
      (inf_qf fun _ => (same_qf ..).imp (same_qf ..)))

theorem realize_transport (w : α → M) :
    (transport n z t a y).Realize w ↔
      BlockTransport n (w z) (w t) (fun r => w ∘ a r) (fun r => w ∘ y r) := by
  simp only [transport,Formula.realize_inf,Formula.realize_iInf,Formula.realize_imp,
    Formula.realize_iSup,MapClause.realize_edge,MapClause.realize_atom,realize_same]
  rfl

noncomputable def matrix (s u v : α) : lang.Formula α :=
  let x := Function.uncurry a
  (thresholdSymbol 0).formula₁ (.var s) ⟹ (thresholdSymbol 1).formula₁ (.var t) ⟹
    (Formula.iInf fun i => MapWeightClause.defined n z (a i) (y i)) ⟹
    (Formula.iInf fun i => Formula.iInf fun j =>
      (Term.equal (.var (x i)) (.var (x j))).not ⟹ MapWeightClause.weight (n-1) (x i) (x j) s) ⟹
    (transport n z t a y ⊓
      ((MatchesRow n a u v ⟹ MatchesRow (n+1) (Family.pad y) u v) ⊓
       (MatchesRow (n+1) (Family.pad y) u v ⟹ MatchesRow n a u v)))

theorem matrix_qf (s u v : α) : (matrix n z t a y s u v).IsQF := by
  have atom {m} (R : lang.Relations m) (w : Fin m → lang.Term α) :
      (R.formula w).IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF
  unfold matrix
  exact (atom ..).imp ((atom ..).imp
    ((inf_qf fun _ => MapWeightClause.defined_qf ..).imp
      ((inf_qf fun _ => inf_qf fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF.not.imp
        (atom ..)).imp ((transport_qf ..).inf
          (((atom ..).imp (atom ..)).inf ((atom ..).imp (atom ..)))))))

theorem realize_matrix (s u v : α) (w : α → M) :
    (matrix n z t a y s u v).Realize w ↔
      Threshold 0 (w s) → Threshold 1 (w t) →
      (∀ r, DefinedTransfer n (w z) (w ∘ a r) (w ∘ y r)) →
      (∀ i j : Fin n × Fin (width n), w (Function.uncurry a i) ≠ w (Function.uncurry a j) →
        Weight (n-1) (w (Function.uncurry a i)) (w (Function.uncurry a j)) (w s)) →
      BlockTransport n (w z) (w t) (fun r => w ∘ a r) (fun r => w ∘ y r) ∧
        (Row n (fun r => w ∘ a r) (w u) (w v) ↔
         Row (n+1) (Family.pad fun r => w ∘ y r) (w u) (w v)) := by
  simp only [matrix, Formula.realize_imp, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_not, Formula.realize_equal, Formula.realize_rel₁, Term.realize_var,
    MapWeightClause.realize_defined, MapWeightClause.realize_weight, realize_transport,
    realize_matchesRow, ← iff_iff_implies_and_implies]
  rfl

abbrev Vars (n : ℕ) :=
  Fin 5 ⊕ ((Fin n × Fin (width n)) ⊕ (Fin n × Fin (width (n+1))))

noncomputable def sentence (n : ℕ) [NeZero n] : lang.Sentence :=
  universal (matrix n (α := Vars n) (.inl 0) (.inl 1)
    (fun i j => .inr (.inl (i,j))) (fun i j => .inr (.inr (i,j))) (.inl 2) (.inl 3) (.inl 4))

theorem realize_iff (n : ℕ) [NeZero n] (M : Type) [lang.Structure M] :
    M ⊨ sentence n ↔ MapBlockLaws n M := by
  rw [sentence,realize_universal]
  simp only [realize_matrix]
  constructor
  · intro h z t s a y hs ht df wt
    have ans (u v : M) := h (Sum.elim ![z,t,s,u,v]
      (Sum.elim (Function.uncurry a) (Function.uncurry y))) hs ht df wt
    exact ⟨(ans z z).1, fun u v => (ans u v).2⟩
  · intro h w hs ht df wt
    have ans := h (w (.inl 0)) (w (.inl 1)) (w (.inl 2))
      (fun i j => w (.inr (.inl (i,j)))) (fun i j => w (.inr (.inr (i,j)))) hs ht df wt
    exact ⟨ans.1, ans.2 _ _⟩

end BlockClause

noncomputable def mapBlockTheory : lang.Theory :=
  {σ | ∃ (n : ℕ) (_ : NeZero n), σ = BlockClause.sentence n}

theorem mapBlockTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ mapBlockTheory) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  obtain ⟨n, hn, rfl⟩ := h
  unfold BlockClause.sentence
  obtain ⟨k, ψ, qf, eq⟩ := universal_of_qf (BlockClause.matrix_qf n (α := BlockClause.Vars n)
    (.inl 0) (.inl 1) (fun i j => .inr (.inl (i,j))) (fun i j => .inr (.inr (i,j)))
    (.inl 2) (.inl 3) (.inl 4))
  exact ⟨k, ψ, qf.isExistential, eq⟩

theorem model_mapBlock_iff (M : Type) [lang.Structure M] :
    M ⊨ mapBlockTheory ↔ ∀ (n : ℕ) [NeZero n], MapBlockLaws n M := by
  rw [Theory.model_iff]
  constructor
  · exact fun h n hn => (BlockClause.realize_iff n M).mp (h _ ⟨n, hn, rfl⟩)
  · rintro h σ ⟨n, hn, rfl⟩
    exact (BlockClause.realize_iff n M).mpr (h n)

end VCSimpler.FO.Auxiliary
