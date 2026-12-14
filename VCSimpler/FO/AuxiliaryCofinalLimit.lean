module

public import VCSimpler.FO.AuxiliaryCofinalMove

/-! # Limits of presentations agreeing through increasing heights

At stage n a bijection to the reference model presents the entire
language through height n+1. Each subsequent bijection preserves those
relations on all tuples. Consequently each formula, with arbitrary
parameters, agrees with its interpretation at every sufficiently late
stage.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Cofinal

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {X M : Type} [lang.Structure M]

structure Tower (X M : Type) [lang.Structure M] where
  f : ℕ → X ≃ M
  step : ∀ n, ∀ {k} (s : lang.Relations k), s.val.1 ≤ n+1 →
    ∀ a : Fin k → X, RelMap s (f (n+1) ∘ a) ↔ RelMap s (f n ∘ a)

namespace Tower

variable (D : Tower X M)

/-- Use the first stage at which the relation is fixed forever. -/
@[instance_reducible] def model : lang.Structure X where
  RelMap r a := RelMap r (D.f (r.val.1 - 1) ∘ a)

theorem rel_iff (n : ℕ) {k} (s : lang.Relations k) (hs : s.val.1 ≤ n+1)
    (a : Fin k → X) :
    letI := D.model
    RelMap s (D.f n ∘ a) ↔ RelMap s a := by
  have start : s.val.1 - 1 ≤ n := by omega
  induction n,start using Nat.le_induction with
  | base => exact Iff.rfl
  | succ n hn ih => exact (D.step n s (by omega) a).trans (ih (by omega))

private theorem term {α : Type} {k : ℕ} (n : ℕ) (v : α → X) (a : Fin k → X)
    (t : lang.Term (α ⊕ Fin k)) :
    letI := D.model
    t.realize (Sum.elim (D.f n ∘ v) (D.f n ∘ a)) =
      D.f n (t.realize (Sum.elim v a)) := by
  cases t with
  | var i => cases i <;> rfl
  | func u _ => exact nomatch u

/-- A single stage works for every assignment of the parameters and
of the currently bound variables. -/
theorem realize {α : Type} {k} (φ : lang.BoundedFormula α k) :
    letI := D.model
    ∃ h, ∀ n ≥ h, ∀ (v : α → X) (a : Fin k → X),
      φ.Realize (D.f n ∘ v) (D.f n ∘ a) ↔ φ.Realize v a := by
  let _ := D.model
  induction φ with
  | falsum => exact ⟨0,fun _ _ _ _ => Iff.rfl⟩
  | equal t u =>
    refine ⟨0,fun n _ v a => ?_⟩
    simp only [BoundedFormula.Realize, D.term, (D.f n).injective.eq_iff]
  | rel s t =>
    refine ⟨s.val.1,fun n hn v a => ?_⟩
    simp only [BoundedFormula.Realize, D.term]
    exact D.rel_iff n s (by omega) (fun j => (t j).realize (Sum.elim v a))
  | imp _ _ ih jh =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := jh
    exact ⟨max i j,fun n hn v a => imp_congr (hi n ((le_max_left _ _).trans hn) v a)
      (hj n ((le_max_right _ _).trans hn) v a)⟩
  | all _ ih =>
    obtain ⟨i,hi⟩ := ih
    refine ⟨i,fun n hn v a => ?_⟩
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all, (D.f n).surjective.forall]
    exact forall_congr' fun x => by rw [← Fin.comp_snoc,hi n hn]

theorem elementary : letI := D.model; M ≅[lang] X := by
  let _ := D.model
  apply elementarilyEquivalent_iff.mpr
  intro φ
  obtain ⟨h,hh⟩ := D.realize φ
  have eq := hh h le_rfl default default
  rw [Unique.eq_default (D.f h ∘ (default : Empty → X)),
    Unique.eq_default (D.f h ∘ (default : Fin 0 → X))] at eq
  exact eq

theorem laws (A : Laws M) : letI := D.model; Laws X := by
  let _ := D.model
  exact (model_iff X).mp (D.elementary.theory_model_iff.mp ((model_iff M).mpr A))

theorem unary (n : ℕ) (s : lang.Relations 1) (hs : s.val.1 ≤ n+1) (x : X) :
    letI := D.model
    RelMap s ![D.f n x] ↔ RelMap s ![x] := by
  rw [← show D.f n ∘ ![x] = ![D.f n x] by funext j; fin_cases j; rfl]
  exact D.rel_iff n s hs _

theorem below (n : ℕ) (x y : X) :
    letI := D.model
    Below (D.f n x) (D.f n y) ↔ Below x y := by
  have v := D.rel_iff n ltSymbol (Nat.zero_le _) ![x,y]
  rw [show D.f n ∘ ![x,y] = ![D.f n x,D.f n y] by funext j; fin_cases j <;> rfl] at v
  exact v

theorem order (n : ℕ) (x : X) :
    letI := D.model
    InOrder (D.f n x) ↔ InOrder x :=
  D.unary n SortTag.order.symbol (Nat.zero_le _) x

theorem value (A : Laws M) (n : ℕ) {i : ℕ} (hi : i ≤ n+1) :
    letI := D.model
    D.f n ((D.laws A).order.value i) = A.order.value i := by
  let _ := D.model
  have hs : (thresholdSymbol i).val.1 ≤ n+1 := by
    match i with
    | 0 => exact Nat.zero_le _
    | 1 => exact hi
    | _+2 => exact hi
  exact (A.order.threshold_iff i _).mp
    ((D.unary n _ hs _).mpr ((D.laws A).order.threshold_value _))

theorem retained (n : ℕ) (x : X) (k : Retained (n+1) (D.f n x)) :
    letI := D.model
    Retained (n+1) x := by
  let _ := D.model
  rcases k with o | ⟨i,hi,v⟩ | ⟨i,hi,v⟩
  · exact .inl ((D.order n x).mp o)
  · have h : (SortTag.nodes i).symbol.val.1 ≤ n+1 := by cases i <;> exact hi
    exact .inr (.inl ⟨i,hi,(D.unary n _ h x).mp v⟩)
  · have h : (SortTag.vertices i).symbol.val.1 ≤ n+1 := by cases i <;> exact hi
    exact .inr (.inr ⟨i,hi,(D.unary n _ h x).mp v⟩)

end Tower

/-- Schedule one element at each step. The new position of x at
stage x+1 is already below or equal to the threshold with index x+2
if it belongs to the order, and in a retained sort in all cases. -/
theorem scheduled [Countable M] (A : Laws M) (e : ℕ ≃ M) :
    ∃ D : Tower ℕ M, ∀ x, Retained (x+2) (D.f (x+1) x) ∧
      ¬ Below (A.order.value (x+2)) (D.f (x+1) x) := by
  choose g hg kg bg using fun (n : ℕ) (x : M) => advance A (Nat.succ_pos n) x
  let f : ℕ → ℕ ≃ M := Nat.rec e (fun n u => u.trans (g n (u n)))
  let D : Tower ℕ M := {
    f := f
    step := fun n _ s hs a => hg n (f n n) s hs (f n ∘ a) }
  exact ⟨D,fun n => ⟨kg n (f n n),bg n (f n n)⟩⟩

end VCSimpler.FO.Auxiliary.Cofinal
