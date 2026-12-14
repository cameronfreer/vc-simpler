module

public import VCSimpler.FO.AuxiliaryEffectiveAxiomsBase

/-! # Effective closure of auxiliary matrices with two quantifier blocks -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti
open EffectiveSearch

variable {α : Type} {n m c : ℕ} {P : Sem n}

theorem Codes.neg (h : Codes n c P) :
    Codes n (FormulaCode.not c) (fun M _ v => ¬ P M v) := by
  obtain ⟨φ,hφ,rfl,h⟩ := h
  exact ⟨φ.not,hφ.not,BoundedFormula.code_not _,fun M _ v =>
    BoundedFormula.realize_not.trans (not_congr (h M v))⟩

/-- An ordered finite disjunction, dual to `collect`. The empty list denotes falsity. -/
def alternatives (n : ℕ) (l : List ℕ) (f : ℕ → ℕ) : ℕ :=
  FormulaCode.not (collect n l fun i => FormulaCode.not (f i))

theorem primrec_alternatives [Primcodable α] {k : α → ℕ} {l : α → List ℕ}
    {f : α → ℕ → ℕ} (hk : Primrec k) (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec fun x => alternatives (k x) (l x) (f x) :=
  FormulaCode.primrec_not.comp (primrec_collect hk hl
    (to₂ (FormulaCode.primrec_not.comp (hf.comp fst snd))))

theorem codes_alternatives {l : List ℕ} (e : α → ℕ)
    (cov : ∀ i, i ∈ l ↔ ∃ j, e j = i) (f : ℕ → ℕ) (R : α → Sem n)
    (h : ∀ i, Codes n (f (e i)) (R i)) :
    Codes n (alternatives n l f) (fun M _ v => ∃ i, R i M v) := by
  refine (codes_collect e cov (fun i => FormulaCode.not (f i))
    (fun i M _ v => ¬ R i M v) (fun i => (h i).neg)).neg.congr ?_
  intro M _ v
  simp

/-- Bind just the final `m` slots, leaving the leading `n` slots untouched. -/
def bindLast (n : ℕ) : (m : ℕ) → Form (n+m) → Form n
  | 0, φ => φ
  | m+1, φ => bindLast n m φ.ex

theorem code_bindLast (φ : Form (n+m)) :
    (bindLast n m φ).code = FormulaCode.ex^[m] φ.code := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [bindLast, ih, BoundedFormula.code_ex]
    rfl

theorem isExistential_bindLast (φ : Form (n+m)) (h : φ.IsExistential) :
    (bindLast n m φ).IsExistential := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih φ.ex h.ex

theorem realize_bindLast {M : Type} [lang.Structure M] (φ : Form (n+m)) (v : Fin n → M) :
    (bindLast n m φ).Realize default v ↔
      ∃ w : Fin m → M, φ.Realize default (Fin.append v w) := by
  induction m with
  | zero =>
    have eq (w : Fin 0 → M) : Fin.append v w = v := Fin.append_right_nil v w rfl
    simp only [bindLast, eq, exists_const_iff, Nonempty.intro (Fin.elim0 : Fin 0 → M), true_and]
  | succ m ih =>
    rw [bindLast, ih]
    simp only [BoundedFormula.realize_ex]
    constructor
    · rintro ⟨w,a,h⟩
      exact ⟨Fin.snoc w a, by rwa [Fin.append_snoc]⟩
    · rintro ⟨w,h⟩
      exact ⟨Fin.init w,w (Fin.last m),by rwa [← Fin.append_snoc, Fin.snoc_init_self]⟩

/-- Close a matrix with an explicit universal block followed by an existential
block. Either block may have size zero. -/
def closureCode (n m c : ℕ) := FormulaCode.all^[n] (FormulaCode.ex^[m] c)

theorem primrec_closureCode [Primcodable α] {u e f : α → ℕ}
    (hu : Primrec u) (he : Primrec e) (hf : Primrec f) :
    Primrec fun x => closureCode (u x) (e x) (f x) :=
  primrec_closeAll hu
    (nat_iterate (h := fun _ => FormulaCode.ex) he hf (to₂ (FormulaCode.primrec_ex.comp snd)))

theorem Codes.close {R : Sem (n+m)} (h : Codes (n+m) c R) :
    ∃ ψ : Form n, ψ.IsExistential ∧ ψ.alls.code = closureCode n m c ∧
      ∀ (M : Type) [lang.Structure M], M ⊨ ψ.alls ↔
        ∀ v : Fin n → M, ∃ w : Fin m → M, R M (Fin.append v w) := by
  obtain ⟨φ,hφ,rfl,ok⟩ := h
  refine ⟨bindLast n m φ,isExistential_bindLast φ hφ.isExistential,?_,?_⟩
  · rw [code_alls,code_bindLast]
    rfl
  intro M _
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  exact forall_congr' fun v => (realize_bindLast φ v).trans (exists_congr fun _ => ok M _)

/-- A family of quantified matrices with a specified set of allowed inputs.
Using codes keeps the ordering of binders and finite connectives explicit. -/
def matrixScheme (d : Set α) (u e f : α → ℕ) : lang.Theory :=
  {σ | σ.code ∈ (fun x => closureCode (u x) (e x) (f x)) '' d}

variable {d : Set α} {u e f : α → ℕ} {R : (x : α) → Sem (u x + e x)}
    (h : ∀ x ∈ d, Codes (u x + e x) (f x) (R x))

include h

theorem matrixScheme_forall_exists {σ : lang.Sentence} (hs : σ ∈ matrixScheme d u e f) :
    ∃ k, ∃ ψ : Form k, ψ.IsExistential ∧ σ = ψ.alls := by
  obtain ⟨x,hx,eq⟩ := hs
  obtain ⟨ψ,hψ,code,_⟩ := (h x hx).close
  exact ⟨_,ψ,hψ,BoundedFormula.code_injective (code.trans eq).symm⟩

theorem model_matrixScheme_iff (M : Type) [lang.Structure M] :
    M ⊨ matrixScheme d u e f ↔ ∀ x ∈ d, ∀ v : Fin (u x) → M,
      ∃ w : Fin (e x) → M, R x M (Fin.append v w) := by
  rw [Theory.model_iff]
  constructor
  · intro t x hx
    obtain ⟨ψ,_,code,ok⟩ := (h x hx).close
    exact (ok M).mp (t _ ⟨x,hx,code.symm⟩)
  · rintro t σ ⟨x,hx,eq⟩
    obtain ⟨ψ,_,code,ok⟩ := (h x hx).close
    rw [← BoundedFormula.code_injective (code.trans eq)]
    exact (ok M).mpr (t x hx)

theorem re_matrixScheme [Primcodable α] (hd : REPred (· ∈ d))
    (hu : Primrec u) (he : Primrec e) (hf : Primrec f) :
    REPred (axiomCodes (matrixScheme d u e f)) := by
  apply ((primrec_closureCode hu he hf).to_comp.rePred_mem_image hd).of_eq
  intro c
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨ψ,_,code,_⟩ := (h x hx).close
    exact ⟨_,⟨x,hx,code.symm⟩,code⟩
  · rintro ⟨σ,hs,rfl⟩
    exact hs

end VCSimpler.FO.Auxiliary.EffectiveDiagram
