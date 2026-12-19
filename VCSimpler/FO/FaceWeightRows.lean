module

public import VCSimpler.FO.FaceWeightRequest
public import VCSimpler.FO.FaceWeightLight

/-! # Inherited rows after installing the mixed weights

The edit does not change any row symbol. Its effect on row typing is
controlled by the two placements. Every positive row comes from one
piece, where all of its light pairs have their original weights.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder Construction Restriction
open UnsignedCode.ForRule (pack tableSymbol)

variable {A M : Type} [lang.Structure A] [lang.Structure M] {f : A → M}

namespace Edit

variable (n : ℕ) (y : M) (P : Set M) (w : M → M)

private theorem weight_tag (i : ℕ) : Paste.tag (weightSymbol i).val = .wt i := by
  cases i <;> rfl

theorem row (m : ℕ) [NeZero m] (a : Family m (width m) M) (u v : M) :
    @Row M (model n y P w) m _ a u v ↔ Row m a u v := by
  apply unchanged
  intro eq
  have h := weight_tag (n-1)
  rw [← eq] at h
  have ht : Paste.tag (tableSymbol .factorial m).val = .other := by
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ i => cases i <;> rfl
  rw [ht] at h
  contradiction

theorem order (o : OrderLaws M) : @OrderLaws M (model n y P w) :=
  @OrderLaws.mk M (model n y P w) o.disjoint o.typed o.irrefl o.trans o.linear o.dense
    o.noMin o.noMax o.threshold_mem o.singleton o.increasing

theorem sim (i : ℕ) (a b u : M) :
    @Similarity M (model n y P w) i a b u ↔ Similarity i a b u := by
  apply unchanged
  intro eq
  have h := weight_tag (n-1)
  rw [← eq] at h
  have ht : Paste.tag (similaritySymbol i).val = .sim i := by cases i <;> rfl
  rw [ht] at h
  contradiction

theorem nodes (d : NodeLaws M) : @NodeLaws M (model n y P w) := by
  refine @NodeLaws.mk M (model n y P w) d.parent_typed d.parent ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [sim]; exact d.similarity_typed
  · simp only [sim]; exact d.similarity
  · simp only [sim]; exact d.symm
  · simp only [sim]; exact d.floor
  · simp only [sim]; exact d.ultrametric
  · simp only [sim]; exact d.monotone

theorem tr (m : ℕ) [NeZero m] (z : M) (a r) :
    @transfer M (model n y P w) m _ z a r ↔ transfer m z a r := by
  apply unchanged
  intro eq
  have h := weight_tag (n-1)
  rw [← eq] at h
  have ht : Paste.tag (transferSymbol m).val = .tr m := by
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ i => rfl
  rw [ht] at h
  contradiction

theorem maps {m : ℕ} [NeZero m] (d : MapLaws m M) :
    @MapLaws m _ M (model n y P w) := by
  refine @MapLaws.mk m _ M (model n y P w) ?_ ?_ ?_ ?_
  · simp only [tr,MapClause.Typed,MapClause.Listed,MapClause.EdgeAt,row]
    exact d.typed
  · simp only [tr]; exact d.perm
  · simp only [tr]; exact d.unique
  · simp only [tr,MapClause.Active,MapClause.EdgeAt,row]
    exact d.total

end Edit

variable {I U X : Type} [Finite I] [Finite U] [Finite X]
  {q : ExtensionRequest I U X} {g : (U ⊕ X) ⊕ Unit → M}

/-- The row clause of the paste. It only refers to positive rows and
does not mention weights on the provisional structure. -/
def RowsFromPieces (f : A → M) (q : ExtensionRequest I U X)
    (g : (U ⊕ X) ⊕ Unit → M) : Prop :=
  ∀ m [NeZero m] (a : Family m (width m) M) u v, Row m a u v →
    FromSide f (tableSymbol .factorial m) (pack .factorial a u v) ∨
    (letI := q.full.model
     FromSide g (tableSymbol .factorial m) (pack .factorial a u v))

/-- The row comes with all of its vertices and output values on a single
side. The request's symbol bound puts it within the height of that side. -/
theorem RowsFromPieces.typing (rows : RowsFromPieces f q g)
    (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (left : ∀ h, (diagram h (id : A → A)).Matches f)
    (legal : q.Legal MapBlockLaws) (right : q.full.Matches g) (o : OrderLaws M) :
    RowTyping M := by
  intro m nz a u v h
  rcases rows m a u v h with l | r
  · obtain ⟨b,x,z,rfl,rfl,rfl,_⟩ := FromSide.row l
    exact (piece_of_match (old m) (left m)).typing b x z le_rfl (finiteOrder o m) h
  let _ := q.full.model
  have le : m ≤ q.height := by
    obtain ⟨_,_,raw⟩ := r
    exact (tableSymbol_mem_iff _ _).mp (Diagram.symbol_mem legal.symbols raw)
  obtain ⟨b,x,z,rfl,rfl,rfl,_⟩ := FromSide.row r
  exact (piece_of_match legal.full (request_match legal right)).typing b x z le (finiteOrder o m) h

omit [Finite I] [Finite U] [Finite X] in
theorem RowsFromPieces.edit (rows : RowsFromPieces f q g) (n : ℕ) (y : M)
    (P : Set M) (w : M → M) :
    letI := model n y P w
    RowsFromPieces f q g :=
  fun m _ a u v h => rows m a u v ((Edit.row n y P w m a u v).mp h)

/-- Row typing holds after any edit that preserves the two placements. -/
theorem RowsFromPieces.edited_typing (rows : RowsFromPieces f q g)
    (old : ∀ h, FiniteLaws h A MapBlockLaws) (legal : q.Legal MapBlockLaws)
    (o : OrderLaws M) (n : ℕ) (y : M) (P : Set M) (w : M → M) :
    letI := model n y P w
    (∀ h, (diagram h (id : A → A)).Matches f) → q.full.Matches g → RowTyping M := by
  have rows' := rows.edit n y P w
  have o' := Edit.order n y P w o
  let _ := model n y P w
  exact fun left right => rows'.typing old left legal right o'

end VCSimpler.FO.Auxiliary.FaceWeight
