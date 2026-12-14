module

public import VCSimpler.FO.AuxiliaryEffectiveAgeSyntax
public import VCSimpler.FO.AuxiliaryEffectiveTestsTuples
public import VCSimpler.FO.AuxiliaryEffectiveDiagramSyntax

/-! # Graph formula codes with prescribed semantics -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open Auxiliary.EffectiveAge (conjCode closeCode)

abbrev Sem (n : ℕ) := ∀ V : Type, SimpleGraph V → (Fin n → V) → Prop

/-- A uniform certificate for a graph formula, with all parameters in bound slots. -/
def Codes (n c : ℕ) (P : Sem n) : Prop :=
  ∃ φ : GraphValidity.Form n, φ.code = c ∧ ∀ (V : Type) (G : SimpleGraph V) (v : Fin n → V),
    letI := model G
    φ.Realize default v ↔ P V G v

variable {n m c d : ℕ} {P Q : Sem n}

theorem Codes.congr (h : Codes n c P) (e : ∀ V G v, P V G v ↔ Q V G v) : Codes n c Q := by
  obtain ⟨φ,hφ,a⟩ := h
  exact ⟨φ,hφ,fun V G v => (a V G v).trans (e V G v)⟩

theorem top (n : ℕ) : Codes n (FormulaCode.top n) (fun _ _ _ => True) :=
  ⟨⊤, BoundedFormula.code_top, fun _ _ _ => by simp⟩

theorem bot (n : ℕ) : Codes n (FormulaCode.bot n) (fun _ _ _ => False) :=
  ⟨⊥, BoundedFormula.code_bot, fun _ _ _ => Iff.rfl⟩

theorem equal (i j : Fin n) :
    Codes n (GraphValidity.equalCode n i j) (fun _ _ v => v i = v j) :=
  ⟨_, GraphValidity.code_equal i j, fun _ _ _ => Iff.rfl⟩

theorem adj (i j : Fin n) :
    Codes n (GraphValidity.edgeCode n i j) (fun _ G v => G.Adj (v i) (v j)) :=
  ⟨_, GraphValidity.code_edge i j, fun _ _ _ => Iff.rfl⟩

theorem Codes.not (a : Codes n c P) : Codes n (FormulaCode.not c) (fun V G v => ¬P V G v) := by
  obtain ⟨φ,rfl,h⟩ := a
  refine ⟨φ.not, BoundedFormula.code_not _, ?_⟩
  intro V G v
  let := model G
  rw [BoundedFormula.realize_not, h]

theorem Codes.inf (a : Codes n c P) (b : Codes n d Q) :
    Codes n (FormulaCode.inf c d) (fun V G v => P V G v ∧ Q V G v) := by
  obtain ⟨φ,rfl,h⟩ := a
  obtain ⟨ψ,rfl,g⟩ := b
  refine ⟨φ ⊓ ψ, BoundedFormula.code_inf _ _, ?_⟩
  intro V G v
  let := model G
  rw [BoundedFormula.realize_inf, h, g]

theorem Codes.sup (a : Codes n c P) (b : Codes n d Q) :
    Codes n (FormulaCode.sup c d) (fun V G v => P V G v ∨ Q V G v) := by
  obtain ⟨φ,rfl,h⟩ := a
  obtain ⟨ψ,rfl,g⟩ := b
  refine ⟨φ ⊔ ψ, BoundedFormula.code_sup _ _, ?_⟩
  intro V G v
  let := model G
  rw [BoundedFormula.realize_sup, h, g]

theorem Codes.imp (a : Codes n c P) (b : Codes n d Q) :
    Codes n (FormulaCode.imp c d) (fun V G v => P V G v → Q V G v) := by
  obtain ⟨φ,rfl,h⟩ := a
  obtain ⟨ψ,rfl,g⟩ := b
  refine ⟨φ.imp ψ, BoundedFormula.code_imp _ _, ?_⟩
  intro V G v
  let := model G
  rw [BoundedFormula.realize_imp, h, g]

theorem Codes.iff (a : Codes n c P) (b : Codes n d Q) :
    Codes n (FormulaCode.iff c d) (fun V G v => P V G v ↔ Q V G v) := by
  obtain ⟨φ,rfl,h⟩ := a
  obtain ⟨ψ,rfl,g⟩ := b
  refine ⟨φ.iff ψ, BoundedFormula.code_iff _ _, ?_⟩
  intro V G v
  let := model G
  rw [BoundedFormula.realize_iff, h, g]

theorem codes_conj (f : ℕ → ℕ) (R : Fin m → Sem n) (h : ∀ i : Fin m, Codes n (f i) (R i)) :
    Codes n (conjCode n m f) (fun V G v => ∀ i, R i V G v) := by
  induction m with
  | zero => exact (top n).congr fun _ _ _ => by simp
  | succ m ih =>
    exact ((ih (fun i => R i.castSucc) (fun i => h i.castSucc)).inf (h (Fin.last m))).congr
      fun V G v => by rw [Fin.forall_fin_succ']

def disjoin (n : ℕ) (xs : List ℕ) := xs.foldr FormulaCode.sup (FormulaCode.bot n)

open Primrec in
theorem primrec_disjoin : Primrec₂ disjoin :=
  (list_foldr snd (FormulaCode.primrec_bot.comp fst)
    (FormulaCode.primrec₂_sup.comp (fst.comp snd) (snd.comp snd)).to₂).to₂

theorem codes_disjoin {α : Type} (l : List α) (f : α → ℕ) (R : α → Sem n)
    (h : ∀ i ∈ l, Codes n (f i) (R i)) :
    Codes n (disjoin n (l.map f)) (fun V G v => ∃ i ∈ l, R i V G v) := by
  induction l with
  | nil => exact (bot n).congr fun _ _ _ => by simp
  | cons a l ih =>
    exact ((h a (by simp)).sup (ih fun i hi => h i (by simp [hi]))).congr
      fun _ _ _ => by simp

theorem Codes.ex {R : Sem (n+1)} (a : Codes (n+1) c R) :
    Codes n (FormulaCode.ex c) (fun V G v => ∃ x, R V G (Fin.snoc v x)) := by
  obtain ⟨φ,rfl,h⟩ := a
  refine ⟨φ.ex, BoundedFormula.code_ex _, ?_⟩
  intro V G v
  let := model G
  rw [BoundedFormula.realize_ex]
  exact exists_congr fun _ => h _ _ _

/-- Bind just the last m slots, so a generated test can occur under other binders. -/
theorem bind {R : Sem (n+m)} (a : Codes (n+m) c R) :
    Codes n (closeCode m c) (fun V G v => ∃ w : Fin m → V, R V G (Fin.append v w)) := by
  induction m generalizing c with
  | zero =>
    apply a.congr
    intro V G v
    have e (w : Fin 0 → V) : Fin.append v w = v :=
      funext fun i => Fin.append_left (u := v) (v := w) i
    simp only [e, exists_const_iff, and_iff_right (inferInstance : Nonempty (Fin 0 → V))]
  | succ m ih =>
    exact (ih a.ex).congr fun V G v => by
      constructor
      · rintro ⟨w,x,h⟩
        exact ⟨Fin.snoc w x, by rwa [Fin.append_snoc]⟩
      · rintro ⟨w,h⟩
        exact ⟨Fin.init w, w (Fin.last m), by rwa [← Fin.append_snoc, Fin.snoc_init_self]⟩

end VCSimpler.FO.TriangleGraph.EffectiveTests
