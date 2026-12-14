module

public import VCSimpler.FO.AuxiliaryEffectiveLegalEmbedding
public import VCSimpler.FO.AuxiliaryEffectiveBlockPermitted

/-! # Evaluating S3 queries on induced diagrams

The vertex and threshold slots are the two lists supplied by S5.
Their entries are positions in the original diagram and need not be
consecutive. The block test uses indices into these lists.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveLegal

open EffectiveDiagram Primrec

variable {M : Type} {m h n k : ℕ} {e : M ↪ Fin m} {T : EffectiveDiagram.Table}

/-- Read one row atom, concatenating the edge lists in the same order
as the relation's argument packing. -/
def lookupRow (p : Query) (q : EffectiveBlock.Query) : Bool :=
  holds p.2.2.2 (rowCode (p.1-1), q.1.flatten.map (atSlot p.2.1) ++
    [atSlot p.2.2.1 q.2.1, atSlot p.2.2.1 q.2.2])

theorem primrec_lookupRow : Primrec₂ lookupRow := by
  change Primrec (fun p : Query × EffectiveBlock.Query => lookupRow p.1 p.2)
  unfold lookupRow
  with_reducible repeat' first
    | apply prId | apply prHolds | apply prAtSlot | apply prMapSlots
    | apply primrec_rowCode.comp | apply list_append.comp | apply list_cons.comp
    | apply list_flatten.comp | apply nat_sub.comp | apply EffectiveLegal.left
    | apply EffectiveLegal.right | apply Primrec.const

theorem flatten_tupleList (a : Lists n k) :
    (EffectiveBlock.tupleList a).flatten =
      List.ofFn fun j => (Function.uncurry a (finProdFinEquiv.symm j)).val := by
  rw [List.ofFn_mul]
  unfold EffectiveBlock.tupleList EffectiveBlock.listed
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have eq (z : Fin (n * width n)) (hz : z.val = i.val * width n + j.val) :
      finProdFinEquiv.symm z = (i,j) := by
    apply finProdFinEquiv.symm_apply_eq.mpr
    apply Fin.ext
    rw [hz]
    change i.val * width n + j.val = j.val + width n * i.val
    ac_rfl
  rw [eq _ rfl]
  rfl

theorem entries_atSlot (e : M ↪ Fin m) (x : Fin k → M) (a : Lists n k) :
    (EffectiveBlock.tupleList a).flatten.map (atSlot (List.ofFn (number e ∘ x))) =
      entries e (fun i => x ∘ a i) := by
  rw [flatten_tupleList, List.map_ofFn, entries]
  apply congrArg List.ofFn
  funext j
  exact atSlot_ofFn _ _

theorem lookupRow_iff (ht : T ∈ tables h m) (x : Fin k → M) (t : Fin (n+2) → M)
    (a : Lists (n+1) k) (i j : Fin (n+2)) :
    letI := (read (number e) h T).model
    lookupRow (n+1, List.ofFn (number e ∘ x), List.ofFn (number e ∘ t), T)
      (EffectiveBlock.tupleList a, i.val, j.val) = true ↔
      readTable x t a i j := by
  let _ := (read (number e) h T).model
  simp only [lookupRow, Nat.add_sub_cancel, entries_atSlot, atSlot_ofFn, Function.comp_apply]
  exact read_row ht n (fun r => x ∘ a r) (t i) (t j)

/-- The positive-level convention makes the test total on raw codes,
including the unused input level zero. -/
def sampleTable (n k : ℕ) (p : Query) : Auxiliary.Table (n+1) k :=
  fun a i j => lookupRow p (EffectiveBlock.tupleList a,i.val,j.val) = true

def permittedAt (n k : ℕ) (p : Query) := Permitted admitted (sampleTable n k p)

def permitted (p : Query) : Prop := permittedAt (p.1-1) p.2.1.length p

theorem primrec_permitted : PrimrecPred permitted :=
  EffectiveBlock.primrec_permitted (n := fun p : Query => p.1-1+1)
    (m := fun p => p.2.1.length) (q := fun p => sampleTable (p.1-1) p.2.1.length p)
    (succ.comp (nat_sub.comp fst (const 1))) (list_length.comp (fst.comp snd))
    primrec_lookupRow (fun _ _ _ _ => Iff.rfl)

theorem permitted_iff (ht : T ∈ tables h m) (x : Fin k → M) (t : Fin (n+2) → M) :
    letI := (read (number e) h T).model
    permitted (n+1, List.ofFn (number e ∘ x), List.ofFn (number e ∘ t), T) ↔
      Permitted admitted (readTable x t) := by
  let _ := (read (number e) h T).model
  unfold permitted
  simp only [Nat.add_sub_cancel,List.length_ofFn]
  unfold permittedAt
  apply iff_of_eq
  apply congrArg (@Permitted (n+1) k inferInstance admitted)
  funext a i j
  exact propext (lookupRow_iff ht x t a i j)

theorem checksPermitted : ChecksPermitted permitted := by
  intro M _ m h e T ht _ _ n k nz _ _ x t _ _
  cases n with
  | zero => exact (nz.out rfl).elim
  | succ i => exact permitted_iff ht x t

/-- The only remaining finite legality test is the S4 check. -/
theorem primrec_legalInputs_of_maps {extra : BlockCondition} {maps : Sample → Prop}
    (ok : ChecksMaps extra maps) (pr : PrimrecPred maps) :
    PrimrecPred (· ∈ legalInputs extra) :=
  primrec_legalInputs_of_checks checksPermitted ok primrec_permitted pr

/-- S3 testing is exact even without S1 or S2, so it also applies to
arbitrary finite induced structures which need not be closed diagrams. -/
theorem queryAll_permitted_iff {d : List ℕ} (sp : Spans e d) (ht : T ∈ tables h m) :
    queryAll permitted h d T ↔ @TableLaws admitted M (read (number e) h T).model := by
  let D := read (number e) h T
  let _ := D.model
  simp only [queryAll,List.mem_range,Nat.lt_succ_iff,all_vectors sp,names_iff ht,light_iff ht]
  constructor
  · intro b i k nz bound x t a c
    cases i with
    | zero => exact (nz.out rfl).elim
    | succ j =>
      have jh : j < h := Diagram.threshold_bound (D := D) rfl (a (Fin.last (j+1)))
      exact (permitted_iff (e := e) ht x t).mp (b j jh k bound x t a c)
  · intro b i _ k bound x t a c
    exact (permitted_iff (e := e) ht x t).mpr (b (i+1) k bound x t a c)

def checkS3 (p : Sample) : Prop :=
  typedRows p.1 p.2.1 p.2.2 ∧ queryAll permitted p.1 p.2.1 p.2.2

theorem primrec_checkS3 : PrimrecPred checkS3 :=
  primrec_typedRows.and (primrec_queryAll primrec_permitted)

theorem checkS3_iff {d : List ℕ} (sp : Spans e d) (ht : T ∈ tables h m) :
    letI := (read (number e) h T).model
    checkS3 (h,d,T) ↔ RowTyping M ∧ TableLaws admitted M :=
  and_congr (typedRows_iff sp ht) (queryAll_permitted_iff sp ht)

end VCSimpler.FO.Auxiliary.EffectiveLegal
