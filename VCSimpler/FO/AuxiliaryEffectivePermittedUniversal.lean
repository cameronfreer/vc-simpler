module

public import VCSimpler.FO.AuxiliaryEffectivePermitted
public import VCSimpler.FO.AuxiliaryEffectiveAxioms
public import VCSimpler.FO.AuxiliaryRestriction

/-! # Universal axioms excluding rejected finite diagrams

This compiler takes a test on a finite unmarked induced structure.
The generated sentence forbids a realization of the complete atomic
diagram, including inequalities. Ordered lists fix the syntax of every
conjunction independently of the finite enumerations in the abstract laws.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram.Exclusion

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti
open EffectiveSearch EffectiveLegal

abbrev Input := ℕ × ℕ × EffectiveDiagram.Table

def sample (p : Input) : Sample := (p.1,List.range p.2.1,p.2.2)

def rejected (test : Sample → Prop) (p : Input) :=
  p.2.2 ∈ tables p.1 p.2.1 ∧ ¬ test (sample p)

def code (p : Input) : ℕ :=
  FormulaCode.all^[p.2.1]
    (FormulaCode.not (matrix p.1 p.2.1 (List.range p.2.1) p.2.2))

theorem primrec_rejected {test : Sample → Prop} (ht : PrimrecPred test) :
    PrimrecPred (rejected test) := by
  have eq : PrimrecRel (@Eq EffectiveDiagram.Table) := Primrec.eq
  have mem : PrimrecPred fun p : Input => p.2.2 ∈ tables p.1 p.2.1 :=
    (eq.exists_mem_list.comp (primrec_tables.comp fst (fst.comp snd))
      (snd.comp snd)).of_eq fun p => by simp
  exact mem.and (ht.comp (fst.pair ((list_range.comp (fst.comp snd)).pair (snd.comp snd)))).not

theorem primrec_code : Primrec code :=
  primrec_closeAll (fst.comp snd) (FormulaCode.primrec_not.comp
    (primrec_matrix fst (fst.comp snd) (list_range.comp (fst.comp snd)) (snd.comp snd)))

def theory (test : Sample → Prop) : lang.Theory :=
  {σ | ∃ p, rejected test p ∧ code p = σ.code}

variable {n h : ℕ} {T : EffectiveDiagram.Table} {test : Sample → Prop}

theorem spans_range (n : ℕ) :
    Spans (Function.Embedding.refl (Fin n)) (List.range n) := by
  intro i
  rw [List.mem_range]
  exact ⟨fun h => ⟨⟨i,h⟩,rfl⟩,by rintro ⟨j,rfl⟩; exact j.isLt⟩

noncomputable def diagram (h n : ℕ) (T : EffectiveDiagram.Table) :=
  read (number (Function.Embedding.refl (Fin n))) h T

theorem correct (h n : ℕ) (T : EffectiveDiagram.Table) :
    ∃ φ : Form n, φ.IsQF ∧ φ.alls.code = code (h,n,T) ∧
      ∀ (M : Type) [lang.Structure M],
        M ⊨ φ.alls ↔ ∀ v : Fin n → M, ¬(diagram h n T).Matches v := by
  obtain ⟨φ,q,c,r⟩ := codes_matrix (spans_range n) h T
  refine ⟨φ.not,q.not,?_,?_⟩
  · rw [code_alls,BoundedFormula.code_not,c]
    rfl
  · intro M _
    rw [Sentence.Realize,BoundedFormula.realize_alls]
    exact forall_congr' fun v => BoundedFormula.realize_not.trans (not_congr (r M v))

theorem universal {σ : lang.Sentence} (hσ : σ ∈ theory test) :
    ∃ k, ∃ φ : Form k, φ.IsQF ∧ σ = φ.alls := by
  obtain ⟨⟨h,n,T⟩,_,e⟩ := hσ
  obtain ⟨φ,q,c,_⟩ := correct h n T
  exact ⟨n,φ,q,BoundedFormula.code_injective (c.trans e).symm⟩

theorem forall_exists {σ : lang.Sentence} (hσ : σ ∈ theory test) :
    ∃ k, ∃ φ : Form k, φ.IsExistential ∧ σ = φ.alls := by
  obtain ⟨k,φ,q,e⟩ := universal hσ
  exact ⟨k,φ,q.isExistential,e⟩

theorem codes_iff (test : Sample → Prop) (x : ℕ) :
    axiomCodes (theory test) x ↔ x ∈ code '' {p | rejected test p} := by
  constructor
  · rintro ⟨σ,⟨p,hp,e⟩,rfl⟩
    exact ⟨p,hp,e⟩
  · rintro ⟨⟨h,n,T⟩,hp,rfl⟩
    obtain ⟨φ,_,c,_⟩ := correct h n T
    exact ⟨φ.alls,⟨_,hp,c.symm⟩,c⟩

theorem re_theory (ht : PrimrecPred test) : REPred (axiomCodes (theory test)) := by
  have hr : REPred (· ∈ {p | rejected test p}) :=
    (primrec_rejected ht).computablePred.to_re
  exact (primrec_code.to_comp.rePred_mem_image hr).of_eq fun x => (codes_iff test x).symm

/-- A test is interpreted on the structure obtained by restricting to the
chosen slots, keeping exactly the unmarked symbols through the given height. -/
abbrev Property := (h n : ℕ) → lang.Structure (Fin n) → Prop

def Checks (test : Sample → Prop) (P : Property) :=
  ∀ {h n : ℕ} {T : EffectiveDiagram.Table}, T ∈ tables h n →
    (test (h,List.range n,T) ↔ P h n (diagram h n T).model)

theorem model_iff {P : Property} (ok : Checks test P) (M : Type) [lang.Structure M] :
    M ⊨ theory test ↔
      ∀ h n (v : Fin n → M), Function.Injective v → P h n (Restriction.diagram h v).model := by
  rw [Theory.model_iff]
  constructor
  · intro model h n v inj
    obtain ⟨T,ht,eq⟩ := exists_table (number (Function.Embedding.refl (Fin n)))
      (fun i => i.isLt) (Restriction.diagram h v) (h := h) rfl
    change diagram h n T = _ at eq
    rw [← eq,← ok ht]
    by_contra bad
    obtain ⟨φ,_,c,meaning⟩ := correct h n T
    have forbids := (meaning M).mp (model _ ⟨(h,n,T),⟨ht,bad⟩,c.symm⟩)
    exact forbids v (eq.symm ▸ Restriction.diagram_matches h v inj)
  · rintro all σ ⟨⟨h,n,T⟩,⟨ht,bad⟩,e⟩
    obtain ⟨φ,_,c,meaning⟩ := correct h n T
    rw [← BoundedFormula.code_injective (c.trans e),meaning]
    intro v matchD
    apply bad
    apply (ok ht).mpr
    rw [Restriction.eq_diagram (h := h) rfl matchD]
    exact all h n v matchD.1

end VCSimpler.FO.Auxiliary.EffectiveDiagram.Exclusion
