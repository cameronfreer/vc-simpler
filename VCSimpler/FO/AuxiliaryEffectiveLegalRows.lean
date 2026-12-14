module

public import VCSimpler.FO.AuxiliaryEffectiveLegalRecognition

/-! # Effective S3 typing on the raw rows of an induced diagram -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveLegal

open EffectiveDiagram Primrec Encodable

open UnsignedCode.ForRule (tableSymbol)

/-- Enumerate all tuples, including repeated coordinates, in a possibly
nonconsecutive set of slot numbers. -/
def vectors (d : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (vectors d k).flatMap fun xs => d.map fun i => i :: xs

theorem primrec_vectors : Primrec₂ vectors := by
  let g := fun (d : List ℕ) (p : ℕ × List (List ℕ)) =>
    p.2.flatMap fun xs => d.map fun i => i :: xs
  have hg : Primrec₂ g := by
    unfold g
    exact to₂ (list_flatMap (snd.comp snd) (to₂
      (list_map (fst.comp fst) (to₂ (list_cons.comp snd (snd.comp fst))))))
  apply (nat_rec (const [[]]) hg).of_eq
  intro d k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [vectors]
    exact congrArg (fun l => g d (k,l)) ih

variable {M : Type} {m h n : ℕ} {e : M ↪ Fin m} {T : EffectiveDiagram.Table} {d : List ℕ}

theorem vectors_span (sp : Spans e d) (k : ℕ) (l : List ℕ) :
    l ∈ vectors d k ↔ ∃ f : Fin k → M, List.ofFn (number e ∘ f) = l := by
  induction k generalizing l with
  | zero =>
    simp only [vectors,List.mem_singleton,List.ofFn_zero]
    exact ⟨fun a => ⟨Fin.elim0,a.symm⟩,fun ⟨_,a⟩ => a.symm⟩
  | succ k ih =>
    rw [vectors,List.mem_flatMap]
    constructor
    · rintro ⟨xs,hx,hi⟩
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hi
      obtain ⟨x,rfl⟩ := (sp _).mp mem
      obtain ⟨f,rfl⟩ := (ih _).mp hx
      refine ⟨Fin.cons x f,?_⟩
      rw [List.ofFn_succ]
      simp [Function.comp_def]
    · rintro ⟨f,rfl⟩
      rw [List.ofFn_succ]
      exact ⟨_,(ih _).mpr ⟨fun j => f j.succ,rfl⟩,
        List.mem_map.mpr ⟨_,(sp _).mpr ⟨f 0,rfl⟩,rfl⟩⟩

def entries (e : M ↪ Fin m) (a : Fin n → Fin (width n) → M) :=
  List.ofFn fun j => number e (Function.uncurry a (finProdFinEquiv.symm j))

theorem all_entries (sp : Spans e d) (n : ℕ) (P : List ℕ → Prop) :
    (∀ l ∈ vectors d (n * width n), P l) ↔
    ∀ a : Fin n → Fin (width n) → M, P (entries e a) := by
  constructor
  · exact fun b a => b _ ((vectors_span sp _ _).mpr
      ⟨fun j => Function.uncurry a (finProdFinEquiv.symm j),rfl⟩)
  · intro b l hl
    obtain ⟨f,rfl⟩ := (vectors_span sp _ _).mp hl
    simpa only [entries,Function.uncurry,Prod.mk.eta,Equiv.apply_symm_apply,
      Function.comp_def] using b (fun i j => f (finProdFinEquiv (i,j)))

theorem on_entries (a : Fin n → Fin (width n) → M) (P : ℕ → Prop) :
    (∀ x ∈ entries e a, P x) ↔ ∀ i j, P (number e (a i j)) := by
  constructor
  · intro b i j
    apply b
    apply (List.mem_ofFn' _ _).mpr
    exact ⟨finProdFinEquiv (i,j),by simp⟩
  · intro b x hx
    obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).mp hx
    exact b _ _

/-- Index i denotes the table of mathematical level i+1. -/
def rowCode (i : ℕ) : Symbol := symbolCode ⟨_, tableSymbol .factorial (i+1)⟩

theorem primrec_rowCode : Primrec rowCode := by
  have high : Primrec (fun i : ℕ => rowCode (i+1)) := by
    have two : Primrec (fun i : ℕ => i+2) := succ.comp succ
    exact Primrec.pair (nat_add.comp (nat_mul.comp two (primrec_width.comp two)) (const 2))
      (Primrec₂.natPair.comp two
        (const (encode (Sum.inl UnsignedCode.Level.table : UnsignedCode.Level ⊕ SignedCode.Transition))))
  apply (nat_casesOn₁ (rowCode 0) high).of_eq
  rintro (_|i) <;> rfl

def row (T : EffectiveDiagram.Table) (i : ℕ) (l : List ℕ) (u v : ℕ) :=
  holds T (rowCode i,l ++ [u,v]) = true

theorem read_row (ht : T ∈ tables h m) (i : ℕ)
    (a : Fin (i+1) → Fin (width (i+1)) → M) (u v : M) :
    row T i (entries e a) (number e u) (number e v) ↔
      @Row M (read (number e) h T).model (i+1) inferInstance a u v := by
  have eq : List.ofFn (number e ∘ UnsignedCode.ForRule.pack .factorial a u v) =
      entries e a ++ [number e u, number e v] := by
    rw [← List.map_ofFn,UnsignedCode.ForRule.pack,List.ofFn_fin_append,List.map_append,List.map_ofFn]
    rfl
  unfold row
  rw [← eq]
  exact (read_rel _ ht _ _).symm

def typedRows (h : ℕ) (d : List ℕ) (T : EffectiveDiagram.Table) : Prop :=
  ∀ i ∈ List.range h, ∀ l ∈ vectors d ((i+1) * width (i+1)), ∀ u ∈ d, ∀ v ∈ d,
    row T i l u v →
      (∀ x ∈ l, vertex T i x) ∧
      (∀ t ∈ d, threshold T 0 t → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → weight T i x y t) ∧
      (∃ j ∈ List.range (i+1), threshold T (j+1) u) ∧
      (∃ j ∈ List.range (i+1), threshold T (j+1) v)

theorem prRows {α : Type} [Primcodable α] {t : α → EffectiveDiagram.Table}
    {l : α → List ℕ} {i u v : α → ℕ} (ht : Primrec t) (hi : Primrec i)
    (hl : Primrec l) (hu : Primrec u) (hv : Primrec v) :
    PrimrecPred fun x => row (t x) (i x) (l x) (u x) (v x) :=
  Primrec.eq.comp (primrec_holds.comp ht (Primrec.pair (primrec_rowCode.comp hi)
    (list_append.comp hl (list_cons.comp hu (list_cons.comp hv (const [])))))) (const true)

theorem prVectors {α : Type} [Primcodable α] {d : α → List ℕ} {i : α → ℕ}
    (hd : Primrec d) (hi : Primrec i) :
    Primrec fun x => vectors (d x) (i x * width (i x)) :=
  primrec_vectors.comp hd (nat_mul.comp hi (primrec_width.comp hi))

theorem primrec_typedRows : PrimrecPred fun p : Sample => typedRows p.1 p.2.1 p.2.2 := by
  unfold typedRows
  repeat' with_reducible first
    | apply prId
    | apply allSlots
    | apply someSlot
    | apply PrimrecPred.and
    | apply prNe
    | apply implies
    | apply prRows
    | apply prVectors
    | apply pr_vertex
    | apply pr_threshold
    | apply pr_weight
    | apply prRange
    | apply prSucc
    | apply EffectiveLegal.left
    | apply EffectiveLegal.right
    | exact Primrec.const _

private theorem threshold_index [lang.Structure M] (x : M) (i : ℕ) :
    (∃ j < i+1, Threshold (j+1) x) ↔ ∃ j, 1 ≤ j ∧ j ≤ i+1 ∧ Threshold j x := by
  constructor
  · rintro ⟨j,hj,t⟩
    exact ⟨j+1,by omega,by omega,t⟩
  · rintro ⟨_|j,hj,hk,t⟩
    · omega
    · exact ⟨j,by omega,t⟩

theorem typedRows_iff (sp : Spans e d) (ht : T ∈ tables h m) :
    typedRows h d T ↔ @RowTyping M (read (number e) h T).model := by
  let D := read (number e) h T
  let _ := D.model
  simp only [typedRows,List.mem_range,all_entries sp,all_span sp,read_row ht,
    on_entries,read_vertex ht,read_threshold ht,read_weight ht,
    ne_eq,(number e).injective.eq_iff,threshold_index]
  constructor
  · intro b n nz a u v hu
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ i =>
      have bound : i < h := (tableSymbol_mem_iff h (i+1)).mp
        (Diagram.symbol_mem (D := D) rfl hu)
      obtain ⟨A,B,C,F⟩ := b i bound a u v hu
      exact ⟨A,B,C,F⟩
  · intro b i _ a u v hu
    have t := b (i+1) a u v hu
    exact ⟨t.vertex,t.light,t.grade,t.entry⟩

end VCSimpler.FO.Auxiliary.EffectiveLegal
