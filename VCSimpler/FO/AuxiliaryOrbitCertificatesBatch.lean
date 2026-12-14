module

public import VCSimpler.FO.AuxiliaryOrbitCertificates
public import VCSimpler.FO.TriangleEffectiveTestsExclusive
public import VCSimpler.FO.AuxiliaryEffectiveLegalRecognition
public import VCSimpler.FO.AuxiliaryEffectiveAxiomsBase

/-! # Checking a finite auxiliary diagram on designated graph vertices -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.OrbitCertificates

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TauCeti
open PrimeEffective EffectiveSearch AgeProof EffectiveAge
open TriangleGraph.EffectiveTests
open EffectiveDiagram (symbolCode holds key read number Spans cells primrec_cells mem_cells)
open scoped EffectiveSearch.Graph

variable {q : Code} {n k : ℕ} {G : SimpleGraph ℕ} {ι : Type} {e : ι ↪ Fin q.1}
  {l : List ℕ} {α : Type} [Primcodable α]

/-- A counterexample is an induced copy satisfying a disjunct. -/
def counter (q : Code) (xs : List ℕ) :=
  closeCode q.1 (FormulaCode.inf (matrixCode q) (disjoin q.1 xs))

def passes (q : Code) (xs : List ℕ) := ¬ consequences graphTheory (counter q xs)

theorem primrec_counter : Primrec₂ counter := by
  open Primrec in
    exact (primrec_closeCode.comp (fst.comp fst)
      (FormulaCode.primrec₂_inf.comp (primrec_matrixCode.comp fst)
        (primrec_disjoin.comp (fst.comp fst) snd))).to₂

theorem computable_passes (ha : REPred (consequences graphTheory)) :
    ComputablePred fun p : Code × List ℕ => passes p.1 p.2 :=
  (preimage (computable_codes graphTheory_isComplete ha GraphValidity.prim_sentence.computablePred)
    (Primrec.to_comp primrec_counter)).not

theorem passes_iff (m : Models G) (xs : List ℕ) (c : ι → ℕ) (P : ι → Sem q.1)
    (cover : ∀ x, x ∈ xs ↔ ∃ i, c i = x) (code : ∀ i, Codes q.1 (c i) (P i)) :
    passes q xs ↔ ∀ f : graph q ↪g G, ∀ i, ¬ P i ℕ G f := by
  let := HubFormulas.model G
  have : ℕ ⊨ graphTheory := m
  obtain ⟨φ,eq,ok⟩ := codes_choices xs c P cover code
  have hc : (matrix q ⊓ φ).exs.code = counter q xs := by
    rw [code_exs,BoundedFormula.code_inf,code_matrix,eq]; rfl
  rw [passes,← hc,consequences_code,← graphTheory_isComplete.realize_sentence_iff _ ℕ]
  simp only [Sentence.Realize,BoundedFormula.realize_exs,BoundedFormula.realize_inf,
    realize_matrix,ok]
  exact ⟨fun bad f i yes => bad ⟨f,⟨f.injective,fun _ _ => f.map_rel_iff⟩,i,yes⟩,
    fun h ⟨v,⟨inj,adj⟩,i,yes⟩ => h ⟨⟨v,inj⟩,fun {a b} => adj a b⟩ i yes⟩

def wrong (n : ℕ) (T : EffectiveDiagram.Table) (a : EffectiveDiagram.Atom) :=
  EffectiveDiagram.signed (!(holds T a)) (literal n true a)

def batch (q : Code) (h : ℕ) (l : List ℕ) (T : EffectiveDiagram.Table) :=
  (cells h q.1 l).map (wrong q.1 T)

theorem pr_batch {q : α → Code} {h : α → ℕ} {l : α → List ℕ} {T : α → EffectiveDiagram.Table}
    (hq : Primrec q) (hh : Primrec h) (hl : Primrec l) (ht : Primrec T) :
    Primrec fun x => batch (q x) (h x) (l x) (T x) := by
  open Primrec in
    exact list_map (primrec_cells hh (fst.comp hq) hl)
      (EffectiveDiagram.primrec_signed.comp
        (Primrec.not.comp (EffectiveDiagram.primrec_holds.comp (ht.comp fst) snd))
        (prim_literal ((fst.comp hq).comp fst) (const true) snd)).to₂

def markBatch (q : Code) (m : ℕ) (z : List ℕ) :=
  (List.range (m+1)).map fun i =>
    FormulaCode.not (literal q.1 true (symbolCode ⟨1,markSymbol i⟩,[z.getD i 0]))

theorem pr_markBatch {q : α → Code} {m : α → ℕ} {z : α → List ℕ}
    (hq : Primrec q) (hm : Primrec m) (hz : Primrec z) :
    Primrec fun x => markBatch (q x) (m x) (z x) := by
  open Primrec in
    exact list_map (list_range.comp (succ.comp hm))
      (FormulaCode.primrec_not.comp (prim_literal ((fst.comp hq).comp fst) (const true)
        ((EffectiveDiagram.primrec_markSymbol.comp snd).pair
          (list_cons.comp ((list_getD 0).comp (hz.comp fst) snd) (const []))))).to₂

open TriangleGraph.CutLift

/-- Every test in the batch has the interpretation supplied by the actual
decoded structure. The labels can be sparse in the ambient finite graph. -/
theorem batch_iff (m : Models G) (sp : Spans e l) (h : ℕ) (T : EffectiveDiagram.Table)
    (a : (graph q ↪g G) → ι → Center G)
    (val : ∀ f i, (a f i).val = f (e i)) :
    letI := TriangleGraph.T2.decode lang G
    passes q (batch q h l T) ↔ ∀ f, (read (number e) h T).Matches (a f) := by
  let := TriangleGraph.T2.decode lang G
  let I := Σ s : ↥(unmarkedSymbols h), Fin s.val.1 → ι
  let K := fun i : I => key (number e) i.1.val i.2
  let c (i : I) := wrong q.1 T (K i)
  let P : I → Sem q.1 := fun i _ H v =>
    letI := HubFormulas.model H
    ¬ ((TriangleGraph.T2.literal i.1.val.2 true).Realize (v ∘ e ∘ i.2) ↔ holds T (K i) = true)
  have cover (x) : x ∈ batch q h l T ↔ ∃ i, c i = x := by
    rw [batch,List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨s,t,rfl⟩ := (mem_cells sp a).mp ha
      exact ⟨⟨s,t⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,(mem_cells sp _).mpr ⟨i.1,i.2,rfl⟩,rfl⟩
  have code (i : I) : Codes q.1 (c i) (P i) := by
    have b := codes_literal i.1.val.2 true (e ∘ i.2)
    change Codes q.1 (EffectiveDiagram.signed (!(holds T (K i)))
      (literal q.1 true (K i))) (P i)
    unfold P
    cases holds T (K i) with
    | false => exact b.congr fun _ _ _ => by simp
    | true => exact b.not.congr fun _ _ _ => by simp
  rw [passes_iff m _ c P cover code]
  have eq (f : graph q ↪g G) (i : I) : ¬ P i ℕ G f ↔
      (RelMap i.1.val.2 (a f ∘ i.2) ↔ holds T (K i) = true) := by
    have v : f ∘ e ∘ i.2 = Subtype.val ∘ (a f ∘ i.2) := funext fun j => (val f _).symm
    unfold P
    rw [not_not,v]
    rfl
  refine forall_congr' fun f => ⟨fun p => ⟨?_,fun s t => (eq f ⟨s,t⟩).mp (p _)⟩,
    fun b i => (eq f i).mpr (b.2 _ _)⟩
  intro i j hij
  exact e.injective (f.injective ((val f i).symm.trans ((congrArg Subtype.val hij).trans (val f j))))

theorem markBatch_iff (m : Models G) {z : List ℕ} (a : (graph q ↪g G) → ℕ → Center G)
    (u : ℕ → Fin q.1) (hu : ∀ i ≤ k, (u i).val = z.getD i 0)
    (val : ∀ f i, (a f i).val = f (u i)) :
    letI := TriangleGraph.T2.decode lang G
    passes q (markBatch q k z) ↔ ∀ f, ∀ i ≤ k, Marked i (a f i) := by
  let := TriangleGraph.T2.decode lang G
  let c (i : Fin (k+1)) := FormulaCode.not
    (literal q.1 true (symbolCode ⟨1,markSymbol i⟩,[z.getD i 0]))
  let P : Fin (k+1) → Sem q.1 := fun i _ H v =>
    letI := HubFormulas.model H
    ¬ (TriangleGraph.T2.literal (markSymbol i) true).Realize (v ∘ ![u i])
  have cover (x) : x ∈ markBatch q k z ↔ ∃ i, c i = x := by
    simp only [markBatch,List.mem_map,List.mem_range]
    exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩
  have code (i : Fin (k+1)) : Codes q.1 (c i) (P i) := by
    unfold c
    rw [← hu i (Nat.le_of_lt_succ i.isLt)]
    exact (codes_literal (markSymbol i) true ![u i]).not
  rw [passes_iff m _ c P cover code]
  have eq (f : graph q ↪g G) (i : Fin (k+1)) : ¬ P i ℕ G f ↔ Marked i (a f i) := by
    have v : f ∘ ![u i] = Subtype.val ∘ ![a f i] := by
      funext j; fin_cases j; exact (val f _).symm
    unfold P
    rw [not_not,v]
    rfl
  exact ⟨fun h f i hi => (eq f ⟨i,Nat.lt_succ_of_le hi⟩).mp (h f _),
    fun h f i => (eq f i).mpr (h f _ (Nat.le_of_lt_succ i.isLt))⟩

def centerBatch (q : Code) (l : List ℕ) :=
  l.map fun i => FormulaCode.not (centerCode q.1 i)

theorem pr_centerBatch : Primrec₂ centerBatch := by
  open Primrec in
    exact (list_map snd (FormulaCode.primrec_not.comp
      (primrec_centerCode.comp (fst.comp (fst.comp fst)) snd)).to₂).to₂

theorem centerBatch_iff (m : Models G) (sp : Spans e l) :
    passes q (centerBatch q l) ↔ ∀ f : graph q ↪g G, ∀ i, TriangleGraph.Owner G (f (e i)) := by
  let c (i : ι) := FormulaCode.not (centerCode q.1 (e i))
  let P : ι → Sem q.1 := fun i _ H v => ¬ TriangleGraph.Owner H (v (e i))
  have cover (x) : x ∈ centerBatch q l ↔ ∃ i, c i = x := by
    rw [centerBatch,List.mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨i,rfl⟩ := (sp _).mp hj
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,(sp _).mpr ⟨i,rfl⟩,rfl⟩
  rw [passes_iff m _ c P cover (fun i => (codes_center (e i)).not)]
  simp only [P,not_not]

end VCSimpler.FO.Auxiliary.OrbitCertificates
