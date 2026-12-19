module

public import VCSimpler.FO.AuxiliaryElementarySegments
public import VCSimpler.FO.TriangleEffectivePositiveFree

/-! # Uniform search for finite diagrams excluding a parameter instance -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEffective

open FirstOrder FirstOrder.Language EffectiveSearch EffectiveAge AgeProof
open GraphValidity (term_var)
open EffectivePositive.Free (pack)
open EffectivePositive.Unbind (code)
open scoped EffectiveSearch.Graph

variable {ι : Type*} [Primcodable ι] {G : ι → SimpleGraph ℕ}

private theorem pullback {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → Prop} (h : ComputablePred P) {f : α → β} (hf : Computable f) :
    ComputablePred fun x => P (f x) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨fun x => d (f x),hd.comp hf⟩

private theorem forall_lt {α : Type*} [Primcodable α] {b : α → ℕ} {P : α → ℕ → Prop}
    (hb : Computable b) (h : ComputablePred fun z : α × ℕ => P z.1 z.2) :
    ComputablePred fun x => ∀ i < b x, P x i := by
  have hn := ComputablePred.exists_lt (p := fun x i => ¬ P x i) h.not
  exact (pullback hn.not (Computable.id.pair hb)).of_eq fun _ => by simp

private theorem agrees {α : Type*} [Primcodable α] {f : α → Bool} {P : α → Prop}
    (hf : Computable f) (hp : ComputablePred P) :
    ComputablePred fun x => f x = true ↔ P x := by
  obtain ⟨d,hd,rfl⟩ := ComputablePred.computable_iff.mp hp
  exact (pullback (Primrec.eq (α := Bool)).computablePred (hf.pair hd)).of_eq
    fun _ => Bool.eq_iff_iff

private theorem read_edge {α : Type*} [Primcodable α]
    {p : α → Code} {i j : α → ℕ} (hp : Computable p) (hi : Computable i) (hj : Computable j) :
    Computable fun z => edge (p z) (i z) (j z) := by
  have read : Primrec fun z : Code × ℕ × ℕ => edge z.1 z.2.1 z.2.2 :=
    primrec_edge .fst (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
  exact read.to_comp.comp (hp.pair (hi.pair hj))

open Computable in
private theorem computable_cell
    (adj : ComputablePred fun z : ι × ℕ × ℕ => (G z.1).Adj z.2.1 z.2.2) :
    ComputablePred fun z : ((ι × Code) × ℕ) × ℕ =>
      edge z.1.1.2 z.1.2 z.2 = true ↔ (G z.1.1.1).Adj z.1.2 z.2 := by
  have idx : Computable fun z : ((ι × Code) × ℕ) × ℕ => (z.1.1.1,z.1.2,z.2) :=
    (fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)
  have cp : Computable fun z : ((ι × Code) × ℕ) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
  have ci : Computable fun z : ((ι × Code) × ℕ) × ℕ => z.1.2 := snd.comp fst
  exact agrees (read_edge cp ci snd) (pullback adj idx)

/-- Verify a proposed initial segment by checking the entire finite adjacency table. -/
theorem computable_segment
    (adj : ComputablePred fun z : ι × ℕ × ℕ => (G z.1).Adj z.2.1 z.2.2) :
    ComputablePred fun z : ι × Code => Segment (G z.1) z.2 := by
  have size : Computable fun z : ι × Code => z.2.1 := Computable.fst.comp .snd
  have row := forall_lt (α := (ι × Code) × ℕ) (b := fun z => z.1.2.1)
    (P := fun z j => edge z.1.2 z.2 j = true ↔ (G z.1.1).Adj z.2 j)
    (size.comp .fst) (computable_cell adj)
  exact forall_lt (α := ι × Code) (b := fun z => z.2.1)
    (P := fun z i => ∀ j < z.2.1, edge z.2 i j = true ↔ (G z.1).Adj i j) size row

open Computable in
theorem re_excludes (ha : REPred (consequences graphTheory))
    (adj : ComputablePred fun z : ι × ℕ × ℕ => (G z.1).Adj z.2.1 z.2.2) :
    REPred fun z : ι × ℕ × ℕ => Excludes (G z.1) z.2.1 z.2.2 := by
  have check : ComputablePred fun z : (ι × ℕ × ℕ) × Code =>
      z.1.2.1 ≤ z.2.1 ∧ Segment (G z.1.1) z.2 ∧
        ¬ consequences graphTheory (witnessCode z.2 z.1.2.2) :=
    (Primrec.nat_le.comp (Primrec.fst.comp (Primrec.snd.comp .fst))
      (Primrec.fst.comp .snd)).computablePred.and
      ((pullback (computable_segment adj) ((fst.comp fst).pair snd)).and
        (pullback (computable_queries ha).not (snd.pair (snd.comp (snd.comp fst)))))
  exact REPred.exists check.to_re

section Unbind

variable {n k m : ℕ}

private theorem unpack_term (t : HubFormulas.lang.Term (Empty ⊕ Fin (n+k))) :
    ∃ s : HubFormulas.lang.Term (Fin n ⊕ Fin k),
      s.relabel (BoundedFormula.relabelAux (Sum.inr : Fin n → Empty ⊕ Fin n) k) = t := by
  obtain ⟨i,rfl⟩ := term_var t
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact ⟨.var (.inl j),rfl⟩
  · exact ⟨.var (.inr j),rfl⟩

/-- Split off the parameter slots, including underneath an arbitrary quantifier prefix. -/
private theorem unpack (φ : GraphValidity.Form m) (h : n+k = m) :
    ∃ ψ : HubFormulas.lang.BoundedFormula (Fin n) k, (pack ψ).code = φ.code := by
  induction φ generalizing k with
  | falsum =>
    subst_vars
    exact ⟨⊥,rfl⟩
  | equal s t =>
    subst_vars
    obtain ⟨a,rfl⟩ := unpack_term s
    obtain ⟨b,rfl⟩ := unpack_term t
    exact ⟨.equal a b,rfl⟩
  | rel R ts =>
    subst_vars
    choose ss hss using fun i => unpack_term (ts i)
    refine ⟨.rel R ss,congrArg BoundedFormula.code ?_⟩
    exact congrArg (BoundedFormula.rel R) (funext hss)
  | imp φ ψ ih ik =>
    obtain ⟨a,ha⟩ := ih h
    obtain ⟨b,hb⟩ := ik h
    refine ⟨a.imp b,?_⟩
    rw [pack, BoundedFormula.relabel_imp, BoundedFormula.code_imp, BoundedFormula.code_imp]
    rw [← ha, ← hb]
    rfl
  | all φ ih =>
    obtain ⟨a,ha⟩ := ih (k := k+1) (by omega)
    refine ⟨a.all,?_⟩
    rw [pack, BoundedFormula.relabel_all, BoundedFormula.code_all, BoundedFormula.code_all, ← ha]
    rfl

theorem exists_pack (φ : GraphValidity.Form n) : ∃ ψ : Test n, pack ψ = φ := by
  obtain ⟨ψ,h⟩ := unpack (n := n) (k := 0) φ rfl
  exact ⟨ψ,BoundedFormula.code_injective h⟩

theorem excludes_iff_bounded {H : SimpleGraph ℕ} (h : Models H) (φ : GraphValidity.Form n) :
    letI := HubFormulas.model H
    Excludes H n (code n φ.code) ↔ ¬ φ.Realize default Fin.val := by
  let := HubFormulas.model H
  obtain ⟨ψ,rfl⟩ := exists_pack φ
  rw [pack, EffectivePositive.Unbind.code_relabel, excludes_iff h, Formula.realize_relabel_sumInr]

end Unbind

end VCSimpler.FO.Auxiliary.PrimeEffective
