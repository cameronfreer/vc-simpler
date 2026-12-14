module

public import VCSimpler.FO.AuxiliaryEffectiveDiagramMatrix

/-! # The order condition in an S5 request -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec

open TauCeti FirstOrder.Language.Structure ExtensionRequest

def collect (n : ℕ) (l : List ℕ) (f : ℕ → ℕ) := conjoin n (l.map f)

theorem primrec_collect {α : Type} [Primcodable α] {n : α → ℕ} {l : α → List ℕ}
    {f : α → ℕ → ℕ} (hn : Primrec n) (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec fun x => collect (n x) (l x) (f x) :=
  primrec_conjoin.comp hn (list_map hl hf)

theorem codes_collect {ι : Type} {n : ℕ} {l : List ℕ} (e : ι → ℕ)
    (cov : ∀ i, i ∈ l ↔ ∃ j, e j = i) (f : ℕ → ℕ) (R : ι → Sem n)
    (h : ∀ i, Codes n (f (e i)) (R i)) :
    Codes n (collect n l f) (fun M _ v => ∀ i, R i M v) := by
  refine codes_family _ (f ∘ e) R ?_ h
  intro x
  rw [List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,rfl⟩ := (cov i).mp hi
    exact ⟨j,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,(cov _).mpr ⟨i,rfl⟩,rfl⟩

def thresholdCode (k : ℕ) : Symbol := symbolCode ⟨1,thresholdSymbol k⟩

theorem primrec_thresholdCode : Primrec thresholdCode := by
  have high : Primrec (fun i : ℕ => thresholdCode (i+2)) :=
    Primrec.pair (const 1) (Primrec₂.natPair.comp (succ.comp succ) (const 0))
  apply (nat_casesOn₁ (thresholdCode 0) (nat_casesOn₁ (thresholdCode 1) high)).of_eq
  rintro (_|_|i) <;> rfl

def theta (h n : ℕ) (l : List ℕ) (T : Table) : ℕ :=
  FormulaCode.inf (conjoin n (equalities n l))
    (FormulaCode.inf (collect n l fun i => relCode n (symbolCode ⟨1,SortTag.order.symbol⟩,[i]))
      (FormulaCode.inf (collect n l fun i => collect n l fun j =>
        literal n T (symbolCode ⟨2,ltSymbol⟩,[i,j]))
        (collect n (List.range (h+1)) fun k => collect n l fun i =>
          literal n T (thresholdCode k,[i]))))

theorem primrec_literal {α : Type} [Primcodable α] {n : α → ℕ} {T : α → Table}
    {a : α → Atom} (hn : Primrec n) (ht : Primrec T) (ha : Primrec a) :
    Primrec fun x => literal (n x) (T x) (a x) :=
  primrec_signed.comp (primrec_holds.comp ht ha) (primrec_relCode.comp hn ha)

theorem primrec_theta {α : Type} [Primcodable α] {h n : α → ℕ} {l : α → List ℕ}
    {T : α → Table} (hh : Primrec h) (hn : Primrec n) (hl : Primrec l) (ht : Primrec T) :
    Primrec fun x => theta (h x) (n x) (l x) (T x) := by
  unfold theta
  refine FormulaCode.primrec₂_inf.comp (primrec_conjoin.comp hn (primrec_equalities.comp hn hl))
    (FormulaCode.primrec₂_inf.comp ?_ (FormulaCode.primrec₂_inf.comp ?_ ?_))
  · exact primrec_collect hn hl (to₂ (primrec_relCode.comp (hn.comp fst)
      (Primrec.pair (const _) (list_cons.comp snd (const [])))))
  · exact primrec_collect hn hl (to₂ (primrec_collect (hn.comp fst) (hl.comp fst)
      (to₂ (primrec_literal (hn.comp (fst.comp fst)) (ht.comp (fst.comp fst))
        (Primrec.pair (const _) (list_cons.comp (snd.comp fst) (list_cons.comp snd (const []))))))))
  · exact primrec_collect hn (list_range.comp (succ.comp hh)) (to₂
      (primrec_collect (hn.comp fst) (hl.comp fst) (to₂
        (primrec_literal (hn.comp (fst.comp fst)) (ht.comp (fst.comp fst))
          (Primrec.pair (primrec_thresholdCode.comp (snd.comp fst)) (list_cons.comp snd (const [])))))))

variable {I U X : Type} [Finite I] [Finite U] [Finite X] {q : ExtensionRequest I U X}
  {extra : BlockCondition} {n : ℕ} {l : List ℕ} {T : Table}

def orders (e : ((U ⊕ X) ⊕ Unit) ↪ Fin n) : U ↪ Fin n :=
  (⟨orderPos,fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩ :
    U ↪ ((U ⊕ X) ⊕ Unit)).trans e

theorem codes_theta (hq : q.Legal extra) {e : ((U ⊕ X) ⊕ Unit) ↪ Fin n}
    (sp : Spans (orders e) l) (ht : T ∈ tables q.height n)
    (eq : read (number e) q.height T = q.full) :
    Codes n (theta q.height n l T) (fun _ _ v => q.Ordered (v ∘ orders e)) := by
  let o := orders e
  let a := number o
  have ord : Codes n (collect n l fun i => relCode n (symbolCode ⟨1,SortTag.order.symbol⟩,[i]))
      (fun _ _ v => ∀ i, InOrder (v (o i))) := by
    refine codes_collect a sp _ (fun i _ _ v => InOrder (v (o i))) ?_
    intro i
    apply (codes_rel SortTag.order.symbol ![o i]).congr
    intro M _ v
    rw [show v ∘ ![o i] = ![v (o i)] by funext j; fin_cases j; rfl]
    rfl
  have lt : Codes n (collect n l fun i => collect n l fun j =>
      literal n T (symbolCode ⟨2,ltSymbol⟩,[i,j]))
      (fun _ _ v => ∀ i j, Below (v (o i)) (v (o j)) ↔ q.lt i j) := by
    refine codes_collect a sp _ (fun i _ _ v => ∀ j, Below (v (o i)) (v (o j)) ↔ q.lt i j) ?_
    intro i
    refine codes_collect a sp _ (fun j _ _ v => Below (v (o i)) (v (o j)) ↔ q.lt i j) ?_
    intro j
    have readLt := read_rel (number e) ht ltSymbol ![orderPos i,orderPos j]
    rw [eq] at readLt
    have b := readLt.symm.trans (hq.ordered.2.2.1 i j)
    apply ((codes_rel ltSymbol ![o i,o j]).signed
      (holds T (symbolCode ⟨2,ltSymbol⟩,[a i,a j]))).congr
    intro M _ v
    rw [show v ∘ ![o i,o j] = ![v (o i),v (o j)] by funext x; fin_cases x <;> rfl]
    exact iff_congr Iff.rfl b
  have th : Codes n (collect n (List.range (q.height+1)) fun k => collect n l fun i =>
      literal n T (thresholdCode k,[i]))
      (fun _ _ v => ∀ (k : Fin (q.height+1)) i,
        Threshold k.val (v (o i)) ↔ i = q.old (q.named k)) := by
    refine codes_collect (Fin.val : Fin (q.height+1) → ℕ) (fun i => ?_) _
      (fun k _ _ v => ∀ i, Threshold k.val (v (o i)) ↔ i = q.old (q.named k)) ?_
    · rw [List.mem_range]
      exact ⟨fun hi => ⟨⟨i,hi⟩,rfl⟩,by rintro ⟨j,rfl⟩; exact j.isLt⟩
    intro k
    refine codes_collect a sp _ (fun i _ _ v => Threshold k.val (v (o i)) ↔ i = q.old (q.named k)) ?_
    intro i
    have readTh := read_rel (number e) ht (thresholdSymbol k.val) ![orderPos i]
    rw [eq] at readTh
    have b := readTh.symm.trans (hq.ordered.2.2.2 k i)
    apply ((codes_rel (thresholdSymbol k.val) ![o i]).signed
      (holds T (thresholdCode k.val,[a i]))).congr
    intro M _ v
    rw [show v ∘ ![o i] = ![v (o i)] by funext j; fin_cases j; rfl]
    exact iff_congr Iff.rfl b
  exact (codes_equalities sp).inf (ord.inf (lt.inf th))


end VCSimpler.FO.Auxiliary.EffectiveDiagram
