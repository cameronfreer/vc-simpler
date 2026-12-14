module

public import VCSimpler.FO.AuxiliaryMaps
public import VCSimpler.FO.AuxiliaryWeights

/-! # S4. Nonincrease of weights under defined transport

A proposed strict increase between two candidate maxima must be refuted
by one larger value on one of the two sides. This uses one existential
witness, independently of the widths of the two levels.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {α M : Type} [lang.Structure M] {n : ℕ} [NeZero n]

/-- The constant tuple at the transporting node records undefinedness. -/
def DefinedTransfer (n : ℕ) [NeZero n] (z : M) (a : Fin (width n) → M)
    (y : Fin (width (n+1)) → M) : Prop :=
  transfer n z a y ∧ y ≠ fun _ => z

theorem MapLaws.defined_iff (maps : MapLaws n M) (ord : OrderLaws M)
    {z : M} {a : Fin (width n) → M} {y : Fin (width (n+1)) → M} :
    DefinedTransfer n z a y ↔ transfer n z a y ∧ MapClause.Listed (n+1) y (ord.value 1) := by
  constructor
  · rintro ⟨h, ne⟩
    obtain ⟨t, _, ht, _, out⟩ := maps.typed _ _ _ h
    rw [(ord.threshold_iff 1 t).mp ht] at out
    exact ⟨h, out.resolve_left ne⟩
  · rintro ⟨h, listed⟩
    refine ⟨h, ?_⟩
    rintro rfl
    obtain ⟨_, hz, _⟩ := maps.typed _ _ _ h
    let i : Fin (width (n+1)) := ⟨0, Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)⟩
    exact ord.disjoint (.nodes n) (.vertices n) (by simp) z hz (listed.2.1 i)

/-- Both transfers use the same node. The two input edges may coincide. -/
def MapWeightLaws (n : ℕ) [NeZero n] (M : Type) [lang.Structure M] : Prop :=
  ∀ (z : M) a b y r, DefinedTransfer n z a y → DefinedTransfer n z b r →
    ∀ u v, SetWeight (n-1) (Set.range a ∪ Set.range b) u →
      SetWeight n (Set.range y ∪ Set.range r) v → ¬ Below u v

namespace MapWeightClause

variable {k : ℕ}

def weight (l : ℕ) (x y u : α) : lang.Formula α :=
  (weightSymbol l).formula ![.var x, .var y, .var u]

theorem realize_weight (l : ℕ) (w : α → M) (x y u : α) :
    (weight l x y u).Realize w ↔ Weight l (w x) (w y) (w u) := by
  rw [weight, Formula.realize_rel, Weight, iff_eq_eq]
  refine congrArg (RelMap (weightSymbol l)) (funext ?_)
  intro i
  fin_cases i <;> rfl

/-- Candidates include the default t₀, even if the two lists contain
just one distinct vertex between them. -/
noncomputable def candidate (l : ℕ) (a b : Fin k → α) (u : α) : lang.Formula α :=
  let x := Sum.elim a b
  MapClause.unary (thresholdSymbol 0) u ⊔
    Formula.iSup fun i => Formula.iSup fun j => weight l (x i) (x j) u

theorem realize_candidate (l : ℕ) (w : α → M) (a b : Fin k → α) (u : α) :
    (candidate l a b u).Realize w ↔
      w u ∈ weightValues l (Set.range (w ∘ a) ∪ Set.range (w ∘ b)) := by
  simp only [candidate, Formula.realize_sup, MapClause.unary, Formula.realize_rel₁,
    Term.realize_var, Formula.realize_iSup, realize_weight]
  rw [← Set.Sum.elim_range, ← Sum.comp_elim]
  simp only [weightValues, Set.mem_ofPred_eq, Set.exists_range_iff, Function.comp_apply, Threshold]

noncomputable def defined (n : ℕ) [NeZero n] (z : α) (a : Fin (width n) → α)
    (y : Fin (width (n+1)) → α) : lang.Formula α :=
  MapClause.atom n z a y ⊓ (MapClause.same y (fun _ => z)).not

theorem realize_defined (w : α → M) (z : α) (a : Fin (width n) → α)
    (y : Fin (width (n+1)) → α) :
    (defined n z a y).Realize w ↔ DefinedTransfer n (w z) (w ∘ a) (w ∘ y) := by
  rw [defined, Formula.realize_inf, MapClause.realize_atom, Formula.realize_not,
    MapClause.realize_same]
  rfl

def below (x y : α) : lang.Formula α := ltSymbol.formula₂ (.var x) (.var y)

noncomputable def matrix (n : ℕ) [NeZero n] (z : α) (a b : Fin (width n) → α)
    (y r : Fin (width (n+1)) → α) (u v t : α) : lang.Formula α :=
  let src := candidate (n-1) a b
  let dst := candidate n y r
  defined n z a y ⟹ defined n z b r ⟹ src u ⟹ dst v ⟹ below u v ⟹
    ((src t ⊓ below u t) ⊔ (dst t ⊓ below v t))

theorem realize_matrix (w : α → M) (z : α) (a b : Fin (width n) → α)
    (y r : Fin (width (n+1)) → α) (u v t : α) :
    (matrix n z a b y r u v t).Realize w ↔
      let S := weightValues (n-1) (Set.range (w ∘ a) ∪ Set.range (w ∘ b))
      let T := weightValues n (Set.range (w ∘ y) ∪ Set.range (w ∘ r))
      DefinedTransfer n (w z) (w ∘ a) (w ∘ y) → DefinedTransfer n (w z) (w ∘ b) (w ∘ r) →
      w u ∈ S → w v ∈ T → Below (w u) (w v) →
        (w t ∈ S ∧ Below (w u) (w t)) ∨ (w t ∈ T ∧ Below (w v) (w t)) := by
  simp only [matrix, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    realize_defined, realize_candidate, below, Formula.realize_rel₂, Term.realize_var, Below]

private theorem sup_qf {β : Type} [Finite β] {f : β → lang.Formula α}
    (h : ∀ i, (f i).IsQF) : (Formula.iSup f).IsQF := by
  simp only [Formula.iSup, BoundedFormula.iSup, List.foldr_map]
  apply List.foldrRecOn
  · exact BoundedFormula.isQF_bot
  · exact fun _ ih i _ => (h i).sup ih

theorem candidate_qf (l : ℕ) (a b : Fin k → α) (u : α) :
    (candidate l a b u).IsQF := by
  unfold candidate
  refine BoundedFormula.IsQF.sup ?_ (sup_qf fun _ => sup_qf fun _ => ?_)
  all_goals exact (BoundedFormula.IsAtomic.rel _ _).isQF

theorem defined_qf (z : α) (a : Fin (width n) → α) (y : Fin (width (n+1)) → α) :
    (defined n z a y).IsQF := by
  refine (MapClause.atom_qf ..).inf (BoundedFormula.IsQF.not ?_)
  simp only [MapClause.same, Formula.iInf, BoundedFormula.iInf, List.foldr_map]
  apply List.foldrRecOn
  · exact BoundedFormula.IsQF.top
  · exact fun _ ih _ _ => (BoundedFormula.IsAtomic.equal _ _).isQF.inf ih

private theorem below_qf (x y : α) : (below x y).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem matrix_qf (z : α) (a b : Fin (width n) → α) (y r : Fin (width (n+1)) → α)
    (u v t : α) : (matrix n z a b y r u v t).IsQF := by
  refine (defined_qf z a y).imp ((defined_qf z b r).imp ?_)
  refine (candidate_qf (n-1) a b u).imp ((candidate_qf n y r v).imp ((below_qf u v).imp ?_))
  exact ((candidate_qf (n-1) a b t).inf (below_qf u t)).sup
    ((candidate_qf n y r t).inf (below_qf v t))

/-- Universal parameters are the node, the two putative maxima and the
four edge listings. The one extra variable is the counterexample. -/
abbrev Vars (n : ℕ) :=
  Fin 3 ⊕ (Fin (width n) ⊕ Fin (width n)) ⊕ (Fin (width (n+1)) ⊕ Fin (width (n+1)))

noncomputable def body (n : ℕ) [NeZero n] : lang.Formula (Vars n ⊕ Unit) :=
  matrix n (.inl (.inl 0))
    (fun i => .inl (.inr (.inl (.inl i)))) (fun i => .inl (.inr (.inl (.inr i))))
    (fun i => .inl (.inr (.inr (.inl i)))) (fun i => .inl (.inr (.inr (.inr i))))
    (.inl (.inl 1)) (.inl (.inl 2)) (.inr ())

noncomputable def bind [Finite α] (φ : lang.Formula (α ⊕ Unit)) : lang.Sentence :=
  Formula.iAlls α (BoundedFormula.relabel
    (Sum.elim (Sum.inl ∘ Sum.inr) (fun _ => Sum.inr (0 : Fin 1))) φ).ex

theorem realize_bind [Finite α] (φ : lang.Formula (α ⊕ Unit)) :
    M ⊨ bind φ ↔ ∀ w : α → M, ∃ t : M, φ.Realize (Sum.elim w (fun _ => t)) := by
  rw [bind, Sentence.Realize, Formula.realize_iAlls]
  refine forall_congr' fun w => ?_
  rw [Formula.Realize, BoundedFormula.realize_ex]
  refine exists_congr fun t => ?_
  rw [BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize]
  apply Iff.of_eq
  apply congrArg (Formula.Realize φ)
  funext i
  cases i <;> rfl

noncomputable def sentence (n : ℕ) [NeZero n] : lang.Sentence := bind (body n)

theorem single_witness (n : ℕ) [NeZero n] :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty (k+1), ψ.IsQF ∧ sentence n = ψ.ex.alls := by
  have h : (body n).IsQF := matrix_qf ..
  unfold sentence bind Formula.iAlls
  simp only [BoundedFormula.relabel_ex]
  exact ⟨_, _, (h.relabel _).relabel _, rfl⟩

/-- A strict increase between two candidates forces failure of maximality
on at least one side. This does not require a linear order or total weights. -/
private theorem refute {i j : ℕ} {S T : Set M} (P Q : Prop) (u v : M)
    (h : P → Q → SetWeight i S u → SetWeight j T v → ¬ Below u v) :
    ∃ t, P → Q → u ∈ weightValues i S → v ∈ weightValues j T → Below u v →
      (t ∈ weightValues i S ∧ Below u t) ∨ (t ∈ weightValues j T ∧ Below v t) := by
  by_cases ex : ∃ t, (t ∈ weightValues i S ∧ Below u t) ∨ (t ∈ weightValues j T ∧ Below v t)
  · obtain ⟨t, ht⟩ := ex
    exact ⟨t, fun _ _ _ _ _ => ht⟩
  · refine ⟨u, fun p q hu hv lt => (h p q ⟨hu, ?_⟩ ⟨hv, ?_⟩ lt).elim⟩
    · exact fun t ht e => ex ⟨t, .inl ⟨ht, e⟩⟩
    · exact fun t ht e => ex ⟨t, .inr ⟨ht, e⟩⟩

theorem realize_iff (n : ℕ) [NeZero n] (M : Type) [lang.Structure M] :
    M ⊨ sentence n ↔ MapWeightLaws n M := by
  rw [sentence, realize_bind]
  simp only [body, realize_matrix]
  constructor
  · intro h z a b y r ha hb u v hu hv lt
    obtain ⟨t, ht⟩ := h (Sum.elim ![z, u, v] (Sum.elim (Sum.elim a b) (Sum.elim y r)))
    rcases ht ha hb hu.1 hv.1 lt with ⟨mem, le⟩ | ⟨mem, le⟩
    · exact hu.2 t mem le
    · exact hv.2 t mem le
  · intro h w
    let z := w (.inl 0)
    let a := fun i => w (.inr (.inl (.inl i)))
    let b := fun i => w (.inr (.inl (.inr i)))
    let y := fun i => w (.inr (.inr (.inl i)))
    let r := fun i => w (.inr (.inr (.inr i)))
    exact refute (i := n-1) (j := n) (S := Set.range a ∪ Set.range b)
      (T := Set.range y ∪ Set.range r) (DefinedTransfer n z a y) (DefinedTransfer n z b r)
      (w (.inl 1)) (w (.inl 2)) fun ha hb => h z a b y r ha hb _ _

end MapWeightClause

noncomputable def mapWeightTheory : lang.Theory :=
  {σ | ∃ (n : ℕ) (_ : NeZero n), σ = MapWeightClause.sentence n}

theorem mapWeightTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ mapWeightTheory) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  obtain ⟨n, hn, rfl⟩ := h
  obtain ⟨k, ψ, qf, eq⟩ := MapWeightClause.single_witness n
  exact ⟨k, ψ.ex, qf.isExistential.ex, eq⟩

theorem model_mapWeight_iff (M : Type) [lang.Structure M] :
    M ⊨ mapWeightTheory ↔ ∀ (n : ℕ) [NeZero n], MapWeightLaws n M := by
  rw [Theory.model_iff]
  constructor
  · exact fun h n hn => (MapWeightClause.realize_iff n M).mp (h _ ⟨n, hn, rfl⟩)
  · rintro h σ ⟨n, hn, rfl⟩
    exact (MapWeightClause.realize_iff n M).mpr (h n)

/-- Every output vertex lies on an image edge. Input edges may disappear
and extra edges on the output vertex set do not affect the condition. -/
def ImageCover (n : ℕ) [NeZero n] (z : M) (S T : Set M) : Prop :=
  ∀ x ∈ T, ∃ a y, DefinedTransfer n z a y ∧ Set.range a ⊆ S ∧ Set.range y ⊆ T ∧ x ∈ Set.range y

namespace MapWeightLaws

private theorem values_mono {l : ℕ} {S T : Set M} (sub : S ⊆ T) :
    weightValues l S ⊆ weightValues l T := by
  rintro u (low | ⟨x, hx, y, hy, wt⟩)
  · exact .inl low
  · exact .inr ⟨x, sub hx, y, sub hy, wt⟩

variable (h : MapWeightLaws n M) (ord : OrderLaws M) (weights : WeightLaws M)
  {ι : Type*} {z : M} {a : ι → Fin (width n) → M} {y : ι → Fin (width (n+1)) → M}

include h ord weights

/-- A nondefault output maximum is attained on two vertices, hence
already on two image edges, possibly the same edge. -/
theorem of_cover {S T : Set M} (cover : ImageCover n z S T) {u v : M}
    (hu : SetWeight (n-1) S u) (hv : SetWeight n T v) : ¬ Below u v := by
  intro lt
  rcases hv.1 with low | ⟨x, hx, x', hx', wt⟩
  · exact hu.2 v (.inl low) lt
  obtain ⟨a, y, ha, sa, sy, hy⟩ := cover x hx
  obtain ⟨b, r, hb, sb, sr, hr⟩ := cover x' hx'
  have out : SetWeight n (Set.range y ∪ Set.range r) v :=
    ⟨.inr ⟨x, .inl hy, x', .inr hr, wt⟩,
      fun t ht => hv.2 t (values_mono (Set.union_subset sy sr) ht)⟩
  obtain ⟨s, hs, _⟩ := weights.setWeight_existsUnique ord (n-1)
    ((Set.finite_range a).union (Set.finite_range b))
  have mem : InOrder s := by
    rcases hs.1 with low | ⟨p, _, q, _, hpq⟩
    · exact ord.threshold_mem _ _ low
    · exact (weights.typed _ p q s hpq).2.2.2
  apply h z a b y r ha hb s v hs out
  rcases ord.linear s u mem (ord.typed _ _ lt).1 with eq | below | above
  · exact eq.symm ▸ lt
  · exact ord.trans _ _ _ below lt
  · exact (hu.2 s (values_mono (Set.union_subset sa sb) hs.1) above).elim

theorem family (carried : ∀ i, DefinedTransfer n z (a i) (y i)) {u v : M}
    (hu : SetWeight (n-1) (⋃ i, Set.range (a i)) u)
    (hv : SetWeight n (⋃ i, Set.range (y i)) v) : ¬ Below u v := by
  refine h.of_cover ord weights (z := z) ?_ hu hv
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact ⟨a i, y i, carried i, Set.subset_iUnion (fun j => Set.range (a j)) i,
    Set.subset_iUnion (fun j => Set.range (y j)) i, hi⟩

/-- Every finite family has both maxima and satisfies the weight bound.
This includes the empty family and allows repeated listings. -/
theorem finite_family [Finite ι] (carried : ∀ i, DefinedTransfer n z (a i) (y i)) :
    ∃ u v, SetWeight (n-1) (⋃ i, Set.range (a i)) u ∧
      SetWeight n (⋃ i, Set.range (y i)) v ∧ ¬ Below u v := by
  obtain ⟨u, hu, _⟩ := weights.setWeight_existsUnique ord (n-1)
    (Set.finite_iUnion fun i => Set.finite_range (a i))
  obtain ⟨v, hv, _⟩ := weights.setWeight_existsUnique ord n
    (Set.finite_iUnion fun i => Set.finite_range (y i))
  exact ⟨u, v, hu, hv, h.family ord weights carried hu hv⟩

end MapWeightLaws

/-- The weight step in survival. At each step only the new vertex set
needs to be covered by defined images. The family of edges may change. -/
theorem eventually_light_of_image_covers (ord : OrderLaws M) (weights : WeightLaws M)
    (laws : ∀ (n : ℕ) [NeZero n], MapWeightLaws n M)
    (cofinal : ∀ x, InOrder x → ∃ k, ¬ Below (ord.value k) x)
    {start : ℕ} {S : ℕ → Set M} (fin : ∀ i, (S i).Finite)
    (step : ∀ i, ∃ z, ImageCover (start+i+1) z (S i) (S (i+1))) :
    ∃ k, ∀ i ≥ k, LightSet (start+i) (S i) := by
  choose w hw using fun i => (weights.setWeight_existsUnique ord (start+i) (fin i)).exists
  refine weights.eventually_light ord cofinal hw ?_
  intro i
  obtain ⟨z, cover⟩ := step i
  exact (laws (start+i+1)).of_cover ord weights cover (hw i) (hw (i+1))

end VCSimpler.FO.Auxiliary
