module

public import VCSimpler.FO.AuxiliaryOrder

/-! # S2. Vertex weights in the auxiliary language

The relation indexed by n lives on the vertices of level n+1. A single
sentence at each level gives the graph of a symmetric function on distinct
pairs and excludes the interval from t₀ (exclusive) to tₙ₊₁ (inclusive).
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

def weightSymbol : ℕ → lang.Relations 3
  | 0 => ⟨⟨1, UnsignedCode.Level.weight⟩, rfl⟩
  | n+1 => ⟨⟨n+2, Sum.inl UnsignedCode.Level.weight⟩, rfl⟩

variable {M : Type*} [lang.Structure M]

def Weight (n : ℕ) (x y u : M) := RelMap (weightSymbol n) ![x, y, u]

/-- Every node at a level uses the same weights. Typing rules out loops
as well as weights on vertices of a different level. -/
structure WeightLaws (M : Type*) [lang.Structure M] : Prop where
  total : ∀ n (x y : M), Vertex n x → Vertex n y → x ≠ y → ∃ u, Weight n x y u
  typed : ∀ n (x y u : M), Weight n x y u → Vertex n x ∧ Vertex n y ∧ x ≠ y ∧ InOrder u
  symm : ∀ n (x y u : M), Weight n x y u → Weight n y x u
  unique : ∀ n (x y u v : M), Weight n x y u → Weight n x y v → u = v
  gap : ∀ n (x y u : M), Weight n x y u →
    Threshold 0 u ∨ ∃ t, Threshold (n+1) t ∧ Below t u

namespace WeightClause

open OrderClause (unary ord lt eq unary_qf lt_qf eq_qf)

variable {k : ℕ}

def atom (n : ℕ) (x y u : Fin k) : lang.BoundedFormula Empty k :=
  (weightSymbol n).boundedFormula ![.var (.inr x), .var (.inr y), .var (.inr u)]

theorem realize_atom (n : ℕ) (x y u : Fin k) (v : Empty → M) (w : Fin k → M) :
    (atom n x y u).Realize v w ↔ Weight n (w x) (w y) (w u) := by
  rw [atom, BoundedFormula.realize_rel, Weight, iff_eq_eq]
  refine congr rfl (funext (Fin.cases ?_ (Fin.cases ?_ ?_)))
  · rfl
  · rfl
  · intro i
    simp only [Matrix.cons_val_succ, Matrix.cons_val_fin_one, Term.realize_var, Sum.elim_inr]

/-- The universal variables are x, y and two candidate values u, v.
The witnesses are a value for a valid input pair and, for a nonzero
weight u, a representative of the threshold strictly below it. -/
def matrix (n : ℕ) : lang.BoundedFormula Empty 6 :=
  let vertex := unary (k := 6) (SortTag.vertices n).symbol
  let pair := vertex 0 ⊓ (vertex 1 ⊓ (eq 0 1).not)
  (pair ⟹ atom n 0 1 4) ⊓ (atom n 0 1 2 ⟹
    ((pair ⊓ ord 2) ⊓ (atom n 1 0 2 ⊓ ((atom n 0 1 3 ⟹ eq 2 3) ⊓
      (unary (thresholdSymbol 0) 2 ⊔ (unary (thresholdSymbol (n+1)) 5 ⊓ lt 5 2))))))

def sentence (n : ℕ) : lang.Sentence := ∀' ∀' ∀' ∀' ∃' ∃' matrix n

theorem matrix_qf (n : ℕ) : (matrix n).IsQF := by
  have atom_qf (i j l : Fin 6) : (atom n i j l).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF
  simp only [matrix, ord]
  repeat' first
    | apply atom_qf
    | apply unary_qf
    | apply eq_qf
    | apply lt_qf
    | apply BoundedFormula.IsQF.inf
    | apply BoundedFormula.IsQF.not
    | apply BoundedFormula.IsQF.sup
    | apply BoundedFormula.IsQF.imp

theorem realize_iff (M : Type*) [lang.Structure M] (n : ℕ) :
    M ⊨ sentence n ↔ ∀ x y u v : M, ∃ r t : M,
      (Vertex n x ∧ Vertex n y ∧ x ≠ y → Weight n x y r) ∧
      (Weight n x y u → ((Vertex n x ∧ Vertex n y ∧ x ≠ y) ∧ InOrder u) ∧
        Weight n y x u ∧ (Weight n x y v → u = v) ∧
        (Threshold 0 u ∨ Threshold (n+1) t ∧ Below t u)) := by
  simp only [sentence, matrix, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_not, realize_atom, ord, unary, lt, eq,
    BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inr]
  exact Iff.rfl

end WeightClause

def weightTheory : lang.Theory := Set.range WeightClause.sentence

theorem weightTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ weightTheory) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨4, _, (WeightClause.matrix_qf n).isExistential.ex.ex, rfl⟩

theorem model_weight_iff (M : Type*) [lang.Structure M] :
    M ⊨ weightTheory ↔ WeightLaws M := by
  simp only [Theory.model_iff, weightTheory, Set.forall_mem_range, WeightClause.realize_iff]
  constructor
  · intro h
    constructor
    · intro n x y hx hy ne
      obtain ⟨r, _, hr, _⟩ := h n x y x x
      exact ⟨r, hr ⟨hx, hy, ne⟩⟩
    · intro n x y u hu
      obtain ⟨_, _, _, test⟩ := h n x y u u
      obtain ⟨⟨hx, hy, ne⟩, ho⟩ := (test hu).1
      exact ⟨hx, hy, ne, ho⟩
    · intro n x y u hu
      obtain ⟨_, _, _, test⟩ := h n x y u u
      exact (test hu).2.1
    · intro n x y u v hu hv
      obtain ⟨_, _, _, test⟩ := h n x y u v
      exact (test hu).2.2.1 hv
    · intro n x y u hu
      obtain ⟨_, t, _, test⟩ := h n x y u u
      exact (test hu).2.2.2.imp_right fun ht => ⟨t, ht⟩
  · intro h n x y u v
    have total : ∃ r, Vertex n x ∧ Vertex n y ∧ x ≠ y → Weight n x y r := by
      by_cases p : Vertex n x ∧ Vertex n y ∧ x ≠ y
      · obtain ⟨r, hr⟩ := h.total n x y p.1 p.2.1 p.2.2
        exact ⟨r, fun _ => hr⟩
      · exact ⟨x, fun hp => (p hp).elim⟩
    obtain ⟨r, hr⟩ := total
    by_cases hu : Weight n x y u
    · obtain ⟨hx, hy, ne, ho⟩ := h.typed n x y u hu
      obtain ⟨t, gap⟩ : ∃ t, Threshold 0 u ∨ Threshold (n+1) t ∧ Below t u := by
        rcases h.gap n x y u hu with low | ⟨t, ht⟩
        · exact ⟨x, .inl low⟩
        · exact ⟨t, .inr ht⟩
      exact ⟨r, t, hr, fun _ => ⟨⟨⟨hx, hy, ne⟩, ho⟩, h.symm n x y u hu,
        h.unique n x y u v hu, gap⟩⟩
    · exact ⟨r, x, hr, fun e => (hu e).elim⟩

/-- Pair weights on the indicated vertex set, with the default included
even when the set is empty or a singleton. -/
def weightValues (n : ℕ) (S : Set M) : Set M :=
  {u | Threshold 0 u ∨ ∃ x ∈ S, ∃ y ∈ S, Weight n x y u}

/-- For an edge family take S to be the union of its edges. -/
def SetWeight (n : ℕ) (S : Set M) (u : M) : Prop :=
  u ∈ weightValues n S ∧ ∀ v ∈ weightValues n S, ¬ Below u v

def LightSet (n : ℕ) (S : Set M) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u, Weight n x y u → Threshold 0 u

namespace WeightLaws

variable {n : ℕ} {x y u : M} {S : Set M} (h : WeightLaws M) (o : OrderLaws M)

include h

theorem existsUnique (hx : Vertex n x) (hy : Vertex n y) (ne : x ≠ y) :
    ∃! u, Weight n x y u := by
  obtain ⟨v, hv⟩ := h.total n x y hx hy ne
  exact ⟨v, hv, fun u hu => h.unique n x y u v hu hv⟩

include o

theorem gap_value (hw : Weight n x y u) :
    u = o.value 0 ∨ Below (o.value (n+1)) u := by
  rcases h.gap n x y u hw with low | ⟨t, ht, lt⟩
  · exact .inl ((o.threshold_iff _ _).mp low)
  · rw [(o.threshold_iff _ _).mp ht] at lt
    exact .inr lt

private theorem value_mem (hu : u ∈ weightValues n S) : InOrder u := by
  rcases hu with low | ⟨x, _, y, _, hw⟩
  · exact o.threshold_mem _ _ low
  · exact (h.typed n x y u hw).2.2.2

theorem values_gap (hu : u ∈ weightValues n S) :
    u = o.value 0 ∨ Below (o.value (n+1)) u := by
  rcases hu with low | ⟨_, _, _, _, hw⟩
  · exact .inl ((o.threshold_iff _ _).mp low)
  · exact h.gap_value o hw

private theorem finite_values (n : ℕ) (fin : S.Finite) : (weightValues n S).Finite := by
  have one : {u : M | Threshold 0 u}.Finite :=
    Set.Subsingleton.finite fun _ a _ b => (o.singleton 0).unique a b
  have pairs : (⋃ x ∈ S, ⋃ y ∈ S, {u | Weight n x y u}).Finite :=
    fin.biUnion fun x _ => fin.biUnion fun y _ =>
      Set.Subsingleton.finite fun u a v b => h.unique n x y u v a b
  simpa only [Set.iUnion_ofPred, Set.ofPred_or, exists_prop, weightValues] using one.union pairs

omit h in
private theorem maximum {U : Set M} (fin : U.Finite) (ne : U.Nonempty) :
    ∃ u ∈ U, ∀ v ∈ U, ¬ Below u v := by
  induction U, fin using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty ne).elim
  | @insert a U _ _ ih =>
    rcases U.eq_empty_or_nonempty with rfl | un
    · refine ⟨a, .inl rfl, ?_⟩
      rintro v (rfl | hv)
      · exact o.irrefl _
      · exact False.elim hv
    obtain ⟨u, hu, top⟩ := ih un
    by_cases lt : Below u a
    · refine ⟨a, .inl rfl, ?_⟩
      rintro v (rfl | hv)
      · exact o.irrefl _
      · exact fun e => top _ hv (o.trans _ _ _ lt e)
    · refine ⟨u, .inr hu, ?_⟩
      rintro v (rfl | hv)
      · exact lt
      · exact top _ hv

/-- Every finite set has a unique weight, also for the empty set. -/
theorem setWeight_existsUnique (n : ℕ) (fin : S.Finite) : ∃! u, SetWeight n S u := by
  obtain ⟨u, hu, top⟩ := maximum o (h.finite_values o n fin)
    ⟨o.value 0, .inl (o.threshold_value 0)⟩
  refine ⟨u, ⟨hu, top⟩, fun v hv => ?_⟩
  exact ((o.linear v u (h.value_mem o hv.1) (h.value_mem o hu)).resolve_right
    (fun e => e.elim (hv.2 _ hu) (top _ hv.1)))

theorem light_iff (hw : SetWeight n S u) : LightSet n S ↔ u = o.value 0 := by
  constructor
  · intro light
    apply (o.threshold_iff _ _).mp
    rcases hw.1 with low | ⟨x, hx, y, hy, hxy⟩
    · exact low
    · exact light x hx y hy _ hxy
  · rintro rfl x hx y hy v hv
    apply (o.threshold_iff _ _).mpr
    exact (h.gap_value o hv).resolve_right fun high =>
      hw.2 v (.inr ⟨x, hx, y, hy, hv⟩) (o.trans _ _ _ (o.value_lt (Nat.zero_lt_succ n)) high)

/-- No distinct pair occurs in an empty set or a singleton. -/
theorem setWeight_of_subsingleton (n : ℕ) (sub : S.Subsingleton) :
    SetWeight n S (o.value 0) := by
  obtain ⟨u, hw, _⟩ := h.setWeight_existsUnique o n sub.finite
  have low : LightSet n S := fun x hx y hy v hv =>
    ((h.typed n x y v hv).2.2.1 (sub hx hy)).elim
  rwa [← (h.light_iff o hw).mp low]

theorem familyWeight_existsUnique (n : ℕ) {F : Set (Set M)} (fin : F.Finite)
    (edges : ∀ S ∈ F, S.Finite) : ∃! u, SetWeight n (⋃₀ F) u :=
  h.setWeight_existsUnique o n (fin.sUnion edges)

/-- On a vertex set, lightness can be tested using just the named value t₀. -/
theorem light_iff_pairs (vertices : ∀ x ∈ S, Vertex n x) :
    LightSet n S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Weight n x y (o.value 0) := by
  constructor
  · intro light x hx y hy ne
    obtain ⟨u, hw⟩ := h.total n x y (vertices x hx) (vertices y hy) ne
    rwa [← (o.threshold_iff 0 u).mp (light x hx y hy u hw)]
  · intro pairs x hx y hy u hw
    have ne := (h.typed n x y u hw).2.2.1
    exact (o.threshold_iff _ _).mpr (h.unique n x y _ _ hw (pairs x hx y hy ne))

/-- For an enumeration without repetitions the pair test can use indices. -/
theorem light_range_iff {ι : Type*} {a : ι → M} (inj : Function.Injective a)
    (vertices : ∀ i, Vertex n (a i)) :
    LightSet n (Set.range a) ↔ ∀ i j, i ≠ j → Weight n (a i) (a j) (o.value 0) := by
  rw [h.light_iff_pairs o (Set.forall_mem_range.mpr vertices)]
  simp only [Set.forall_mem_range, inj.ne_iff]

/-- A surviving sequence may start at any level. Nonincrease is expressed
in the structure's own order. Once a threshold bounds the initial value,
the upper alternative in S2 is impossible at every later level. -/
theorem eventually_zero (cofinal : ∀ x, InOrder x → ∃ k, ¬ Below (o.value k) x)
    {start : ℕ} {sets : ℕ → Set M} {w : ℕ → M}
    (valid : ∀ i, w i ∈ weightValues (start + i) (sets i))
    (down : ∀ i, ¬ Below (w i) (w (i+1))) :
    ∃ k, ∀ i ≥ k, w i = o.value 0 := by
  have mem (i) := h.value_mem o (valid i)
  obtain ⟨k, hk⟩ := cofinal (w 0) (mem 0)
  have bound (i) : ¬ Below (o.value k) (w i) := by
    induction i with
    | zero => exact hk
    | succ i ih =>
      intro lt
      rcases o.linear _ _ (mem i) (mem (i+1)) with e | e | e
      · rw [e] at ih
        exact ih lt
      · exact down i e
      · exact ih (o.trans _ _ _ lt e)
  refine ⟨k, fun i hi => (h.values_gap o (valid i)).resolve_right ?_⟩
  intro large
  exact bound i (o.trans _ _ _ (o.value_lt (by omega)) large)

/-- In particular, any sequence of carried families with nonincreasing
maximum weights eventually consists of light families. -/
theorem eventually_light (cofinal : ∀ x, InOrder x → ∃ k, ¬ Below (o.value k) x)
    {start : ℕ} {sets : ℕ → Set M} {w : ℕ → M}
    (weights : ∀ i, SetWeight (start + i) (sets i) (w i))
    (down : ∀ i, ¬ Below (w i) (w (i+1))) :
    ∃ k, ∀ i ≥ k, LightSet (start + i) (sets i) := by
  obtain ⟨k, low⟩ := h.eventually_zero o cofinal (fun i => (weights i).1) down
  exact ⟨k, fun i hi => (h.light_iff o (weights i)).mpr (low i hi)⟩

end WeightLaws

end VCSimpler.FO.Auxiliary
