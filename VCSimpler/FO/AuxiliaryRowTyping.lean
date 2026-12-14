module

public import VCSimpler.FO.AuxiliaryTables
public import VCSimpler.FO.AuxiliaryWeights

/-! # S3 typing of raw table tuples

The input level n is positive. Its vertices and weights have index n - 1.
One extra universal variable tests the zero weight. Output bounds are finite disjunctions.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open UnsignedCode.ForRule (tableSymbol pack)

variable {M : Type} [lang.Structure M] {n : ℕ} [NeZero n]

/-- Local requirements on one true tuple, before checking blocks on light sets. -/
structure RowTyped (n : ℕ) [NeZero n] (a : Fin n → Fin (width n) → M) (u v : M) : Prop where
  vertex : ∀ i j, Vertex (n-1) (a i j)
  light : ∀ t, Threshold 0 t → ∀ i j p q, a i j ≠ a p q → Weight (n-1) (a i j) (a p q) t
  grade : ∃ j, 1 ≤ j ∧ j ≤ n ∧ Threshold j u
  entry : ∃ j, 1 ≤ j ∧ j ≤ n ∧ Threshold j v

def RowTyping (M : Type) [lang.Structure M] : Prop :=
  ∀ (n : ℕ) [NeZero n] (a : Fin n → Fin (width n) → M) (u v : M),
    Row n a u v → RowTyped n a u v

/-- Under S1 and S2 the pair tests give lightness of the entire vertex union. -/
theorem RowTyped.light_range {a : Fin n → Fin (width n) → M} {u v : M}
    (h : RowTyped n a u v) (ord : OrderLaws M) (weights : WeightLaws M) :
    LightSet (n-1) (Set.range (Function.uncurry a)) := by
  have vertices : ∀ x ∈ Set.range (Function.uncurry a), Vertex (n-1) x := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact h.vertex i j
  apply (weights.light_iff_pairs ord vertices).mpr
  rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨p, q⟩, rfl⟩ ne
  exact h.light _ (ord.threshold_value 0) i j p q ne

namespace RowTyping

open OrderClause (unary eq unary_qf eq_qf)

abbrev arity (n : ℕ) := n * width n + 2

def pos (n : ℕ) (i : Fin n) (j : Fin (width n)) : Fin (arity n) :=
  Fin.castAdd 2 (finProdFinEquiv (i, j))

def out (n : ℕ) (j : Fin 2) : Fin (arity n) := Fin.natAdd (n * width n) j

omit [lang.Structure M] in
/-- Splitting an arbitrary tuple into lists and outputs loses no information. -/
theorem pack_raw (n : ℕ) (z : Fin (arity n) → M) :
    pack .factorial (fun i j => z (pos n i j)) (z (out n 0)) (z (out n 1)) = z := by
  funext i
  induction i using Fin.addCases with
  | left i => simp only [pack, Fin.append_left, Function.uncurry, pos, Prod.mk.eta,
      Equiv.apply_symm_apply]
  | right i => fin_cases i <;> simp [pack, out]

theorem raw (h : RowTyping M) (z : Fin (arity n) → M)
    (hz : RelMap (tableSymbol .factorial n) z) :
    RowTyped n (fun i j => z (pos n i j)) (z (out n 0)) (z (out n 1)) := by
  apply h
  rwa [Row, pack_raw]

variable {k : ℕ}

def atom (n : ℕ) [NeZero n] (a : Fin n → Fin (width n) → Fin k) (u v : Fin k) :
    lang.BoundedFormula Empty k :=
  (tableSymbol .factorial n).boundedFormula fun i => .var (.inr (pack .factorial a u v i))

theorem realize_atom (a : Fin n → Fin (width n) → Fin k) (u v : Fin k)
    (e : Empty → M) (w : Fin k → M) :
    (atom n a u v).Realize e w ↔ Row n (fun i j => w (a i j)) (w u) (w v) := by
  rw [atom, BoundedFormula.realize_rel, Row, iff_eq_eq]
  refine congrArg (RelMap (tableSymbol .factorial n)) (funext ?_)
  intro i
  induction i using Fin.addCases with
  | left i => simp [pack, Function.uncurry]
  | right i => fin_cases i <;> simp [pack]

private theorem inf_qf {β : Type} [Finite β] {f : β → lang.BoundedFormula Empty k}
    (h : ∀ i, (f i).IsQF) : (BoundedFormula.iInf f).IsQF := by
  let _ := Fintype.ofFinite β
  suffices aux : ∀ l : List β, ((l.map f).foldr (· ⊓ ·) ⊤).IsQF from aux _
  intro l
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons i l ih => exact (h i).inf ih

noncomputable def output (n : ℕ) (u : Fin k) : lang.BoundedFormula Empty k :=
  BoundedFormula.iSup fun j : Fin n => unary (thresholdSymbol (j.val+1)) u

private theorem output_qf (n : ℕ) (u : Fin k) : (output n u).IsQF := by
  let f := fun j : Fin n => unary (thresholdSymbol (j.val+1)) u
  suffices aux : ∀ l : List (Fin n), ((l.map f).foldr (· ⊔ ·) ⊥).IsQF from aux _
  intro l
  induction l with
  | nil => exact BoundedFormula.isQF_bot
  | cons i l ih => exact (unary_qf ..).sup ih

private theorem realize_output (n : ℕ) (u : Fin k) (e : Empty → M) (w : Fin k → M) :
    (output n u).Realize e w ↔ ∃ j, 1 ≤ j ∧ j ≤ n ∧ Threshold j (w u) := by
  simp only [output, BoundedFormula.realize_iSup, unary, BoundedFormula.realize_rel₁,
    Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨j, h⟩
    exact ⟨j.val+1, Nat.succ_pos _, j.isLt, h⟩
  · rintro ⟨_ | j, lo, hi, h⟩
    · omega
    · exact ⟨⟨j, hi⟩, h⟩

/-- The guard on each pair compares the vertex values, so overlaps across
different edges and repetitions of a whole edge are allowed. -/
noncomputable def matrix (n : ℕ) [NeZero n] (a : Fin n → Fin (width n) → Fin k)
    (u v t : Fin k) : lang.BoundedFormula Empty k :=
  atom n a u v ⟹
    ((BoundedFormula.iInf fun i => BoundedFormula.iInf fun j =>
      unary (SortTag.vertices (n-1)).symbol (a i j)) ⊓
    ((unary (thresholdSymbol 0) t ⟹ BoundedFormula.iInf fun i => BoundedFormula.iInf fun j =>
       BoundedFormula.iInf fun p => BoundedFormula.iInf fun q =>
       ((eq (a i j) (a p q)).not ⟹ WeightClause.atom (n-1) (a i j) (a p q) t)) ⊓
    (output n u ⊓ output n v)))

theorem matrix_qf (a : Fin n → Fin (width n) → Fin k) (u v t : Fin k) :
    (matrix n a u v t).IsQF := by
  have rel (b : Fin n → Fin (width n) → Fin k) (x y : Fin k) : (atom n b x y).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF
  have wt (x y : Fin k) : (WeightClause.atom (n-1) x y t).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF
  unfold matrix
  refine (rel ..).imp ((inf_qf fun _ => inf_qf fun _ => unary_qf ..).inf
    (BoundedFormula.IsQF.inf ?_ ((output_qf ..).inf (output_qf ..))))
  exact (unary_qf ..).imp (inf_qf fun _ => inf_qf fun _ => inf_qf fun _ =>
    inf_qf fun _ => (eq_qf ..).not.imp (wt ..))

/-- The raw relation coordinates come first and the threshold guard comes last. -/
noncomputable def sentence (n : ℕ) [NeZero n] : lang.Sentence :=
  (matrix n (fun i j => (pos n i j).castSucc) (out n 0).castSucc
    (out n 1).castSucc (Fin.last (arity n))).alls

theorem realize_iff (M : Type) [lang.Structure M] (n : ℕ) [NeZero n] :
    M ⊨ sentence n ↔ ∀ (a : Fin n → Fin (width n) → M) (u v : M),
      Row n a u v → RowTyped n a u v := by
  rw [sentence, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [matrix, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_iInf, realize_atom, realize_output,
    WeightClause.realize_atom, BoundedFormula.realize_not, unary, eq,
    BoundedFormula.realize_rel₁, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
  constructor
  · intro h a u v row
    have tests (t : M) := h (Fin.snoc (pack .factorial a u v) t)
    simp only [Fin.snoc_castSucc, Fin.snoc_last, pos, out, pack, Fin.append_left,
      Fin.append_right, Function.uncurry, Equiv.symm_apply_apply, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide] at tests
    have data := tests u row
    exact ⟨data.1, fun t => (tests t row).2.1, data.2.2.1, data.2.2.2⟩
  · intro h w row
    have data := h _ _ _ row
    exact ⟨data.vertex, data.light _, data.grade, data.entry⟩

end RowTyping

noncomputable def rowTypingTheory : lang.Theory :=
  Set.range fun m : ℕ => RowTyping.sentence (m+1)

theorem rowTypingTheory_universal {σ : lang.Sentence} (h : σ ∈ rowTypingTheory) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsQF ∧ σ = ψ.alls := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨RowTyping.arity (m+1) + 1, _, RowTyping.matrix_qf .., rfl⟩

theorem rowTypingTheory_isUniversal {σ : lang.Sentence} (h : σ ∈ rowTypingTheory) :
    σ.IsUniversal := by
  have close {k : ℕ} {φ : lang.BoundedFormula Empty k} (u : φ.IsUniversal) :
      φ.alls.IsUniversal := by
    induction k with
    | zero => exact u
    | succ k ih => exact ih u.all
  obtain ⟨k, ψ, qf, rfl⟩ := rowTypingTheory_universal h
  exact close qf.isUniversal

theorem rowTypingTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ rowTypingTheory) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  obtain ⟨k, ψ, qf, rfl⟩ := rowTypingTheory_universal h
  exact ⟨k, ψ, qf.isExistential, rfl⟩

theorem model_rowTyping_iff (M : Type) [lang.Structure M] :
    M ⊨ rowTypingTheory ↔ RowTyping M := by
  simp only [Theory.model_iff, rowTypingTheory, Set.forall_mem_range, RowTyping.realize_iff]
  constructor
  · intro h n hn
    cases n with
    | zero => exact (hn.out rfl).elim
    | succ m => exact h m
  · exact fun h m => h (m+1)

/-- The same equivalence with no prior assumptions on the input tuple. -/
theorem model_rowTyping_raw_iff (M : Type) [lang.Structure M] :
    M ⊨ rowTypingTheory ↔
      ∀ (n : ℕ) [NeZero n] (z : Fin (RowTyping.arity n) → M),
        RelMap (tableSymbol .factorial n) z →
          RowTyped n (fun i j => z (RowTyping.pos n i j))
            (z (RowTyping.out n 0)) (z (RowTyping.out n 1)) := by
  rw [model_rowTyping_iff]
  constructor
  · exact fun h n _ => h.raw (n := n)
  · intro h n hn a u v row
    simpa only [RowTyping.pos, RowTyping.out, pack, Fin.append_left, Fin.append_right,
      Function.uncurry, Equiv.symm_apply_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      using h n (pack .factorial a u v) row

end VCSimpler.FO.Auxiliary
