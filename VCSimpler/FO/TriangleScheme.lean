module

public import VCSimpler.FO.TriangleNewTest
public import VCSimpler.FO.TriangleAllowed
public import VCSimpler.FO.TriangleTestBound

/-! # First-order axioms for adjoining a triangle -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Scheme

open FirstOrder FirstOrder.Language HubFormulas

variable {V α : Type} {n k : ℕ} (L : Language.{0,0}) [∀ n, Countable (L.Relations n)]

noncomputable def checkAt (o : α) (d : Fin n → α) (A B : Set (Fin n)) (i : Fin k) :
    lang.Formula α :=
  Formula.iAlls (Fin k) ((newTest (.inl o) (Sum.inl ∘ d) A B i Sum.inr).imp
    (Formula.relabel Sum.inr (allow L k)))

theorem realize_checkAt (G : SimpleGraph V) (w : α → V) (o : α) (d : Fin n → α)
    (A B : Set (Fin n)) (i : Fin k) :
    letI := model G
    (checkAt L o d A B i).Realize w ↔
      ∀ c, NewTest G (Set.range (w ∘ d)) ((w ∘ d) '' A) ((w ∘ d) '' B) (w o) i c →
        answers L G k c := by
  let := model G
  rw [checkAt,Formula.realize_iAlls]
  exact forall_congr' fun c => by
    rw [Formula.realize_imp,realize_newTest,Formula.realize_relabel]
    rfl

/-- Only finitely many lengths can occur among the old triangles and one new one. -/
noncomputable def checks (o : α) (d : Fin n → α) (A B : Set (Fin n)) : lang.Formula α :=
  Formula.iInf fun j : Fin (n+2) =>
    if 6 ≤ j.val then Formula.iInf (checkAt L o d A B (k := j.val)) else ⊤

theorem realize_checks (G : SimpleGraph V) (law : Laws G) (w : α → V) (o : α)
    (d : Fin n → α) (A B : Set (Fin n)) :
    letI := model G
    (checks L o d A B).Realize w ↔ ∀ k, 6 ≤ k → ∀ i c,
      NewTest G (Set.range (w ∘ d)) ((w ∘ d) '' A) ((w ∘ d) '' B) (w o) i c →
        answers L G k c := by
  let := model G
  rw [checks,Formula.realize_iInf]
  constructor
  · intro h k hk i c t
    have q := h ⟨k,Nat.lt_succ_of_le (t.bound law _ rfl)⟩
    rw [ite_eq_left hk, Formula.realize_iInf] at q
    exact (realize_checkAt L G w o d A B i).mp (q i) c t
  · intro h j
    split
    · rename_i hj
      rw [Formula.realize_iInf]
      exact fun i => (realize_checkAt L G w o d A B i).mpr (h _ hj i)
    · simp

noncomputable def request (A B : Set (Fin n)) : lang.Sentence :=
  let o : Empty ⊕ (Unit ⊕ Fin n) := .inr (.inl ())
  let d (i : Fin n) : Empty ⊕ (Unit ⊕ Fin n) := .inr (.inr i)
  Formula.iAlls (Unit ⊕ Fin n)
    ((ready o d A B).imp ((checks L o d A B).imp (answer o d A B)))

/-- A sentence for each finite list length and two proposed rows. -/
noncomputable def axioms : lang.Theory :=
  {σ | ∃ n, ∃ A B : Set (Fin n), σ = request L A B}

theorem realize_request (G : SimpleGraph V) (law : Laws G) (A B : Set (Fin n)) :
    letI := model G
    V ⊨ request L A B ↔
      ∀ o (d : Fin n → V), (Owner G o ∧ ClosedTips G (Set.range d) ∧
        Independent G (d '' A) ∧ Independent G (d '' B) ∧ Disjoint (d '' A) (d '' B) ∧
        ∀ x ∈ d '' A ∪ d '' B, ¬G.Adj o x) →
      (∀ k, 6 ≤ k → ∀ i c, NewTest G (Set.range d) (d '' A) (d '' B) o i c → answers L G k c) →
      ∃ x y, Tri G o x y ∧ x ∉ Set.range d ∧ y ∉ Set.range d ∧
        ∀ z ∈ Set.range d, (G.Adj x z ↔ z ∈ d '' A) ∧ (G.Adj y z ↔ z ∈ d '' B) := by
  let := model G
  simp only [request,Sentence.Realize,Formula.realize_iAlls,
    Formula.realize_imp,realize_ready,realize_checks L G law,realize_answer]
  exact ⟨fun h o d => h (Sum.elim (fun _ => o) d),
    fun h w => h (w (.inl ())) (w ∘ Sum.inr)⟩

/-- A listing may have repetitions. In the reverse direction list each tip once. -/
theorem model_iff (G : SimpleGraph V) (law : Laws G) :
    letI := model G
    V ⊨ axioms L ↔ T3 G (answers L G) := by
  let := model G
  rw [Theory.model_iff]
  constructor
  · intro h o ho D A B fin cl sa sb ia ib dis fg ok
    let _ := fin.fintype
    let d : Fin (Fintype.card D) → V := Subtype.val ∘ (Fintype.equivFin D).symm
    have ran : Set.range d = D := by
      ext x
      exact ⟨fun ⟨i,e⟩ => e ▸ ((Fintype.equivFin D).symm i).property,
        fun hx => ⟨Fintype.equivFin D ⟨x,hx⟩,by simp [d]⟩⟩
    have q := (realize_request L G law (d ⁻¹' A) (d ⁻¹' B)).mp
      (h _ ⟨_,_,_,rfl⟩) o d
    rw [Set.image_preimage_eq_of_subset (ran.symm ▸ sa : A ⊆ Set.range d),
      Set.image_preimage_eq_of_subset (ran.symm ▸ sb : B ⊆ Set.range d), ran] at q
    exact q ⟨ho,cl,ia,ib,dis,fg⟩ ok
  · rintro h σ ⟨m,A,B,rfl⟩
    rw [realize_request L G law]
    rintro o d ⟨ho,cl,ia,ib,dis,fg⟩
    exact h o ho _ _ _ (Set.finite_range d) cl (Set.image_subset_range _ _)
      (Set.image_subset_range _ _) ia ib dis fg

end VCSimpler.FO.TriangleGraph.Scheme
