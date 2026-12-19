module

public import VCSimpler.FO.AuxiliaryEffectiveTransportAtoms

/-! # The numerical weight axiom at each positive source level -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti
open EffectiveSearch

namespace Transport

variable {α : Type} [Primcodable α] {i k : ℕ}

def matrix (k i z : ℕ) (a b y r : List ℕ) (u v t : ℕ) :=
  FormulaCode.imp (definedCode k i z a y) <|
  FormulaCode.imp (definedCode k i z b r) <|
  FormulaCode.imp (valueCode k i a b u) <|
  FormulaCode.imp (valueCode k (i+1) y r v) <|
  FormulaCode.imp (ltCode k u v) <|
  eitherCode (FormulaCode.inf (valueCode k i a b t) (ltCode k u t))
    (FormulaCode.inf (valueCode k (i+1) y r t) (ltCode k v t))

theorem prMatrix {c l z u v t : α → ℕ} {a b y r : α → List ℕ}
    (hc : Primrec c) (hl : Primrec l) (hz : Primrec z)
    (ha : Primrec a) (hb : Primrec b) (hy : Primrec y) (hr : Primrec r)
    (hu : Primrec u) (hv : Primrec v) (ht : Primrec t) :
    Primrec fun x => matrix (c x) (l x) (z x) (a x) (b x) (y x) (r x) (u x) (v x) (t x) :=
  FormulaCode.primrec₂_imp.comp (prDefined hc hl hz ha hy) <|
  FormulaCode.primrec₂_imp.comp (prDefined hc hl hz hb hr) <|
  FormulaCode.primrec₂_imp.comp (prValue hc hl ha hb hu) <|
  FormulaCode.primrec₂_imp.comp (prValue hc (succ.comp hl) hy hr hv) <|
  FormulaCode.primrec₂_imp.comp (prLt hc hu hv) <|
  prEither.comp (FormulaCode.primrec₂_inf.comp (prValue hc hl ha hb ht) (prLt hc hu ht))
    (FormulaCode.primrec₂_inf.comp (prValue hc (succ.comp hl) hy hr ht) (prLt hc hv ht))

theorem matrix_codes (z : Fin k) (a b : Fin (width (i+1)) → Fin k)
    (y r : Fin (width (i+2)) → Fin k) (u v t : Fin k) :
    Codes k (matrix k i z (slots a) (slots b) (slots y) (slots r) u v t)
      (fun _ _ w => (MapWeightClause.matrix (i+1) z a b y r u v t).Realize w) := by
  have c := (defined_codes z a y).imp <| (defined_codes z b r).imp <|
    (value_codes i a b u).imp <| (value_codes (i+1) y r v).imp <|
    (lt_codes u v).imp <| either_codes
      ((value_codes i a b t).inf (lt_codes u t))
      ((value_codes (i+1) y r t).inf (lt_codes v t))
  exact c.congr fun _ _ w => (MapWeightClause.realize_matrix w z a b y r u v t).symm

/-- Three leading positions for z,u,v, then both source and both image lists. -/
def size (i : ℕ) := 3 + ((width (i+1) + width (i+1)) + (width (i+2) + width (i+2)))

def orderVars (i : ℕ) : MapWeightClause.Vars (i+1) ≃ Fin (size i) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans
    finSumFinEquiv)).trans finSumFinEquiv

def address (i : ℕ) : MapWeightClause.Vars (i+1) ⊕ Unit → Fin (size i + 1) :=
  Sum.elim (fun x => (orderVars i x).castSucc) (fun _ => Fin.last _)

def segment (k : ℕ) (f : ℕ → ℕ) := (List.range k).map f

theorem slots_segment {j : ℕ} (a : Fin j → Fin k) (f : ℕ → ℕ)
    (h : ∀ i, (a i).val = f i.val) : slots a = segment j f := by
  apply List.ext_getElem
  · simp [slots,segment]
  · intro i hi _
    simp only [slots,List.length_ofFn] at hi
    simpa [slots,segment] using h ⟨i,hi⟩

def bodyCode (i : ℕ) :=
  let p := width (i+1)
  let q := width (i+2)
  matrix (size i + 1) i 0
    (segment p fun j => 3 + j)
    (segment p fun j => 3 + (p + j))
    (segment q fun j => 3 + ((p+p) + j))
    (segment q fun j => 3 + ((p+p) + (q + j)))
    1 2 (size i)

theorem codes_body (i : ℕ) :
    Codes (size i + 1) (bodyCode i)
      (fun _ _ w => (MapWeightClause.body (i+1)).Realize (w ∘ address i)) := by
  let f := address i
  let a : Fin (width (i+1)) → Fin (size i + 1) :=
    fun j => f (.inl (.inr (.inl (.inl j))))
  let b : Fin (width (i+1)) → Fin (size i + 1) :=
    fun j => f (.inl (.inr (.inl (.inr j))))
  let y : Fin (width (i+2)) → Fin (size i + 1) :=
    fun j => f (.inl (.inr (.inr (.inl j))))
  let r : Fin (width (i+2)) → Fin (size i + 1) :=
    fun j => f (.inl (.inr (.inr (.inr j))))
  let p := width (i+1)
  let q := width (i+2)
  unfold bodyCode
  dsimp only
  rw [← slots_segment a (fun j => 3 + j) (fun _ => rfl),
    ← slots_segment b (fun j => 3 + (p+j)) (fun _ => rfl),
    ← slots_segment y (fun j => 3 + ((p+p)+j)) (fun _ => rfl),
    ← slots_segment r (fun j => 3 + ((p+p)+(q+j))) (fun _ => rfl)]
  refine (matrix_codes (i := i) (f (.inl (.inl 0))) a b y r
    (f (.inl (.inl 1))) (f (.inl (.inl 2))) (f (.inr ()))).congr ?_
  intro M _ w
  rw [MapWeightClause.body,MapWeightClause.realize_matrix,MapWeightClause.realize_matrix]
  rfl

theorem prSize : Primrec size := by
  have p := primrec_width.comp succ
  have q := primrec_width.comp (succ.comp succ)
  exact nat_add.comp (const 3) (nat_add.comp (nat_add.comp p p) (nat_add.comp q q))

theorem prSegment {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun x => segment (n x) (f x) := list_map (list_range.comp hn) hf

theorem prBody : Primrec bodyCode := by
  have p := primrec_width.comp succ
  have q := primrec_width.comp (succ.comp succ)
  have pp : Primrec (fun x : ℕ × ℕ => width (x.1+1) + width (x.1+1)) :=
    (nat_add.comp p p).comp fst
  exact prMatrix (succ.comp prSize) Primrec.id (const 0)
    (prSegment p (to₂ (nat_add.comp (const 3) snd)))
    (prSegment p (to₂ (nat_add.comp (const 3) (nat_add.comp (p.comp fst) snd))))
    (prSegment q (to₂ (nat_add.comp (const 3) (nat_add.comp pp snd))))
    (prSegment q (to₂ (nat_add.comp (const 3) (nat_add.comp pp (nat_add.comp (q.comp fst) snd)))))
    (const 1) (const 2) prSize

end Transport

end VCSimpler.FO.Auxiliary.EffectiveDiagram
