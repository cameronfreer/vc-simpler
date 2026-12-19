module

public import VCSimpler.FO.AuxiliaryCutTail

/-! # Reading the path from the complete type of a tuple

Each later projection uses a separate finite formula. Cofinality on the
receiving side identifies the reply to the single path move.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder FirstOrder.Language

variable {M N α β γ : Type} [lang.Structure M] [lang.Structure N]
  {a : α → M} {b : α → N}

/-- Agreement on all auxiliary formulas, with repetitions allowed. -/
def SameType (a : α → M) (b : α → N) : Prop :=
  ∀ φ : lang.Formula α, φ.Realize a ↔ φ.Realize b

namespace SameType

theorem symm (h : SameType a b) : SameType b a := fun φ => (h φ).symm

theorem comp (h : SameType a b) (f : β → α) : SameType (a ∘ f) (b ∘ f) := by
  intro φ
  simpa only [Formula.realize_relabel] using h (Formula.relabel f φ)

theorem eq_iff (h : SameType a b) (i j : α) : a i = a j ↔ b i = b j := by
  simpa only [Formula.realize_equal, Term.realize_var] using
    h (Term.equal (.var i) (.var j))

theorem sort_iff (h : SameType a b) (i : α) (s : SortTag) :
    InSort s (a i) ↔ InSort s (b i) := by
  simpa only [Formula.realize_rel₁, Term.realize_var, InSort] using
    h (s.symbol.formula₁ (.var i))

theorem unused_iff (h : SameType a b) (i : α) :
    a i ∈ Exceptional.unused M ↔ b i ∈ Exceptional.unused N :=
  forall_congr' fun s => not_congr (h.sort_iff i s)

/-- Transfer a finite list of witnesses while pinning specified entries to
coordinates of the original tuple. Neither index map needs to be injective. -/
theorem witnesses [Finite β] [Finite γ] (h : SameType a b) (φ : lang.Formula β)
    (u : β → M) (hu : φ.Realize u) (j : γ → β) (k : γ → α)
    (he : ∀ i, u (j i) = a (k i)) :
    ∃ v : β → N, φ.Realize v ∧ ∀ i, v (j i) = b (k i) := by
  let ψ : lang.Formula α := Formula.iExs β
    (Formula.relabel Sum.inr φ ⊓ Formula.iInf fun i : γ =>
      Term.equal (.var (.inr (j i))) (.var (.inl (k i))))
  have t := h ψ
  simp only [ψ, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
    Formula.realize_iInf, Sum.elim_comp_inr, Formula.realize_equal, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr] at t
  exact t.mp ⟨u,hu,he⟩

private noncomputable def segment (m : ℕ) : lang.Formula (Fin (m+1)) :=
  (Formula.iInf fun i : Fin (m+1) => (markSymbol i).formula₁ (.var i)) ⊓
    Formula.iInf fun i : Fin m =>
      (parentSymbol i).formula₂ (.var i.succ) (.var i.castSucc)

private theorem segment_iff (m : ℕ) (u : Fin (m+1) → M) :
    (segment m).Realize u ↔
      (∀ i : Fin (m+1), Marked i (u i)) ∧
      ∀ i : Fin m, Parent i (u i.succ) (u i.castSucc) := by
  simp only [segment, Formula.realize_inf, Formula.realize_iInf, Formula.realize_rel₁,
    Formula.realize_rel₂, Term.realize_var, Marked, Parent]

theorem projected (h : SameType a b) (A : Laws M) (B : Laws N) (j : α)
    {i m : ℕ} (pr : Projected i m (a j)) : Projected i m (b j) := by
  obtain ⟨p,hp,hj⟩ := (projected_iff_markedThrough A.nodes A.marks pr.le).mp pr
  let u : Fin (m+1) → M := fun l => p l
  have hu : (segment m).Realize u := (segment_iff _ _).mpr
    ⟨fun l => hp.marked l (Nat.le_of_lt_succ l.isLt), fun l => hp.parent l l.isLt⟩
  obtain ⟨v,hv,ev⟩ := h.witnesses _ u hu
    (fun _ : Unit => ⟨i,Nat.lt_succ_of_le pr.le⟩) (fun _ => j) (fun _ => hj)
  obtain ⟨mk,par⟩ := (segment_iff _ _).mp hv
  let q (l : ℕ) := if hl : l ≤ m then v ⟨l,Nat.lt_succ_of_le hl⟩ else b j
  apply (projected_iff_markedThrough B.nodes B.marks pr.le).mpr
  refine ⟨q,⟨?_,?_⟩,?_⟩
  · intro l hl
    rw [show q l = v ⟨l,Nat.lt_succ_of_le hl⟩ from dite_eq_left hl]
    exact mk ⟨l,Nat.lt_succ_of_le hl⟩
  · intro l hl
    simp only [q,dite_eq_left (show l+1 ≤ m from hl),dite_eq_left hl.le]
    exact par ⟨l,hl⟩
  · simpa only [q,dite_eq_left pr.le] using ev ()

theorem near_iff (h : SameType a b) (A : Laws M) (B : Laws N) (j : α) (i : ℕ) :
    Near i (a j) ↔ Near i (b j) :=
  ⟨fun u m le => h.projected A B j (u m le),
   fun v m le => h.symm.projected B A j (v m le)⟩

/-- The point named at the last coordinate is forced to be the true path node. -/
theorem path_reply (h : SameType a b) (A : Laws M) (B : Laws N)
    (co : B.order.Cofinal) {p : ℕ → M} {q : ℕ → N}
    (hp : MarkedPath p) (hq : MarkedPath q) (j : α) (i : ℕ)
    (hj : a j = p i) : b j = q i := by
  apply (hq.near_iff B.order B.nodes B.marks co).mp
  apply (h.near_iff A B j i).mp
  rw [hj]
  exact hp.near A.marks i

end SameType

end VCSimpler.FO.Auxiliary.LabelRead
