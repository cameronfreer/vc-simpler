module

public import VCSimpler.FO.AuxiliaryNodes

/-! # The marked balls in S1

Lean level n means mathematical level n + 1. Its ball uses threshold n + 1.
The diagonal is included by equality, since similarity only has values on
distinct nodes. -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

def markSymbol : ℕ → lang.Relations 1
  | 0 => ⟨⟨1, UnsignedCode.Level.marked⟩, rfl⟩
  | n+1 => ⟨⟨n+2, Sum.inl UnsignedCode.Level.marked⟩, rfl⟩

variable {M : Type*} [lang.Structure M]

def Marked (n : ℕ) (x : M) := RelMap (markSymbol n) ![x]

inductive MarkClause where
  | typed (n : ℕ)
  | nonempty (n : ℕ)
  | inside (n : ℕ)
  | closed (n : ℕ)
  | parent (n : ℕ)

/-- The marked set is the ball about any of its members. -/
structure MarkLaws (M : Type*) [lang.Structure M] : Prop where
  typed : ∀ n (x : M), Marked n x → Node n x
  nonempty : ∀ n, ∃ x : M, Marked n x
  ball : ∀ n (x y : M), Marked n x → Node n y →
    (Marked n y ↔ x = y ∨ ∃ t z, Threshold (n+1) t ∧
      Similarity n x y z ∧ (t = z ∨ Below t z))
  parent : ∀ n (x y : M), Marked (n+1) x → Parent n x y → Marked n y

/-- With the threshold predicates interpreted, the marked set is exactly
the ball at the named value about any marked node, including its center. -/
theorem MarkLaws.ball_iff (h : MarkLaws M) (ord : OrderLaws M) {n : ℕ} {x : M}
    (hx : Marked n x) (y : M) :
    Marked n y ↔ Node n y ∧ (x = y ∨ ∃ z, Similarity n x y z ∧
      (ord.value (n+1) = z ∨ Below (ord.value (n+1)) z)) := by
  constructor
  · intro hy
    have node := h.typed n y hy
    refine ⟨node, ?_⟩
    rcases (h.ball n x y hx node).mp hy with e | ⟨t, z, ht, sim, le⟩
    · exact .inl e
    · rw [(ord.threshold_iff _ _).mp ht] at le
      exact .inr ⟨z, sim, le⟩
  · rintro ⟨node, e | ⟨z, sim, le⟩⟩
    · exact e ▸ hx
    · exact (h.ball n x y hx node).mpr (.inr ⟨_, z, ord.threshold_value _, sim, le⟩)

namespace MarkClause

open OrderClause (unary lt eq unary_qf lt_qf eq_qf)

variable {k : ℕ}

def sim (n : ℕ) (i j l : Fin k) : lang.BoundedFormula Empty k :=
  (similaritySymbol n).boundedFormula ![.var (.inr i), .var (.inr j), .var (.inr l)]

def par (n : ℕ) (i j : Fin k) : lang.BoundedFormula Empty k :=
  (parentSymbol n).boundedFormula₂ (.var (.inr i)) (.var (.inr j))

def near (n : ℕ) : lang.BoundedFormula Empty 4 :=
  unary (thresholdSymbol (n+1)) 2 ⊓ (sim n 0 1 3 ⊓ (eq 2 3 ⊔ lt 2 3))

def sentence : MarkClause → lang.Sentence
  | .typed n => ∀' (unary (markSymbol n) 0 ⟹ unary (SortTag.nodes n).symbol 0)
  | .nonempty n => ∃' unary (markSymbol n) 0
  | .inside n => ∀' ∀' ∃' ∃' (unary (markSymbol n) 0 ⟹ unary (markSymbol n) 1 ⟹
      (eq 0 1 ⊔ near n))
  | .closed n => ∀' ∀' ∀' ∀' (unary (markSymbol n) 0 ⟹ unary (SortTag.nodes n).symbol 1 ⟹
      near n ⟹ unary (markSymbol n) 1)
  | .parent n => ∀' ∀' (unary (markSymbol (n+1)) 0 ⟹ par n 0 1 ⟹ unary (markSymbol n) 1)

def Holds (M : Type*) [lang.Structure M] : MarkClause → Prop
  | .typed n => ∀ x : M, Marked n x → Node n x
  | .nonempty n => ∃ x : M, Marked n x
  | .inside n => ∀ x y : M, Marked n x → Marked n y →
      x = y ∨ ∃ t z, Threshold (n+1) t ∧ Similarity n x y z ∧ (t = z ∨ Below t z)
  | .closed n => ∀ x y t z : M, Marked n x → Node n y →
      (Threshold (n+1) t ∧ Similarity n x y z ∧ (t = z ∨ Below t z)) → Marked n y
  | .parent n => ∀ x y : M, Marked (n+1) x → Parent n x y → Marked n y

private theorem realize_sim (n : ℕ) (i j l : Fin k) (v : Empty → M) (xs : Fin k → M) :
    (sim n i j l).Realize v xs ↔ Similarity n (xs i) (xs j) (xs l) := by
  rw [sim, BoundedFormula.realize_rel, Similarity, iff_eq_eq]
  refine congrArg (RelMap (similaritySymbol n)) (funext ?_)
  intro a
  fin_cases a <;> rfl

private theorem inside_iff (n : ℕ) (x y : M) :
    (∃ t z, Marked n x → Marked n y →
      x = y ∨ (Threshold (n+1) t ∧ Similarity n x y z ∧ (t = z ∨ Below t z))) ↔
    (Marked n x → Marked n y →
      x = y ∨ ∃ t z, Threshold (n+1) t ∧ Similarity n x y z ∧ (t = z ∨ Below t z)) := by
  constructor
  · rintro ⟨t, z, h⟩ hx hy
    exact (h hx hy).imp_right fun e => ⟨t, z, e⟩
  · intro h
    by_cases both : Marked n x ∧ Marked n y
    · rcases h both.1 both.2 with e | ⟨t, z, e⟩
      · exact ⟨x, x, fun _ _ => .inl e⟩
      · exact ⟨t, z, fun _ _ => .inr e⟩
    · exact ⟨x, x, fun hx hy => (both ⟨hx, hy⟩).elim⟩

theorem realize_iff (M : Type*) [lang.Structure M] (c : MarkClause) :
    M ⊨ c.sentence ↔ Holds M c := by
  cases c <;> simp only [sentence, Holds, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, BoundedFormula.realize_inf, near, realize_sim, par, unary, lt, eq,
    BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inr]
  all_goals try exact Iff.rfl
  exact forall₂_congr fun x y => inside_iff _ x y

private theorem near_qf (n : ℕ) : (near n).IsQF :=
  (unary_qf ..).inf (((BoundedFormula.IsAtomic.rel _ _).isQF).inf
    ((eq_qf ..).sup (lt_qf ..)))

theorem forall_exists (c : MarkClause) :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ c.sentence = ψ.alls := by
  cases c with
  | typed n => exact ⟨1, _, ((unary_qf ..).imp (unary_qf ..)).isExistential, rfl⟩
  | nonempty n => exact ⟨0, _, (unary_qf ..).isExistential.ex, rfl⟩
  | inside n => exact ⟨2, _, ((unary_qf ..).imp ((unary_qf ..).imp
      ((eq_qf ..).sup (near_qf n)))).isExistential.ex.ex, rfl⟩
  | closed n => exact ⟨4, _, ((unary_qf ..).imp ((unary_qf ..).imp
      ((near_qf n).imp (unary_qf ..)))).isExistential, rfl⟩
  | parent n =>
    have q : (par (k := 2) n 0 1).IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF
    exact ⟨2, _, ((unary_qf ..).imp (q.imp (unary_qf ..))).isExistential, rfl⟩

end MarkClause

def markTheory : lang.Theory := Set.range MarkClause.sentence

theorem markTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ markTheory) :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ σ = ψ.alls := by
  obtain ⟨c, rfl⟩ := h
  exact c.forall_exists

theorem model_mark_iff (M : Type*) [lang.Structure M] :
    M ⊨ markTheory ↔ MarkLaws M := by
  simp only [Theory.model_iff, markTheory, Set.forall_mem_range, MarkClause.realize_iff]
  constructor
  · intro h
    refine ⟨fun n => h (.typed n), fun n => h (.nonempty n), ?_, fun n => h (.parent n)⟩
    intro n x y hx hy
    refine ⟨h (.inside n) x y hx, ?_⟩
    rintro (rfl | ⟨t, z, e⟩)
    · exact hx
    · exact h (.closed n) x y t z hx hy e
  · intro h c
    cases c with
    | typed n => exact h.typed n
    | nonempty n => exact h.nonempty n
    | inside n => exact fun x y hx hy => (h.ball n x y hx (h.typed n y hy)).mp hy
    | closed n => exact fun x y t z hx hy e => (h.ball n x y hx hy).mpr (.inr ⟨t, z, e⟩)
    | parent n => exact h.parent n

end VCSimpler.FO.Auxiliary
