module

public import VCSimpler.FO.DiamondTests
public import VCSimpler.FO.HubFormulas

/-! # The existential test in the language of one binary relation -/

@[expose] public section

namespace VCSimpler.FO.Diamond

open FirstOrder FirstOrder.Language HubFormulas Vertex
variable {V α β X Y : Type} {k r : ℕ}

private theorem all_qf [Finite β] {f : β → lang.Formula α}
    (h : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  let _ := Fintype.ofFinite β
  suffices aux : ∀ l : List β, ((l.map f).foldr (· ⊓ ·) ⊤).IsQF from aux _
  intro l
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons i l ih => exact (h i).inf ih

def shapeFormula (x b c d : α) : lang.Formula α :=
  (eq x b).not ⊓ ((edge x b).not ⊓ (edge x c ⊓ (edge x d ⊓
    (edge b c ⊓ (edge b d ⊓ edge c d)))))

private theorem shape_qf (x b c d : α) : (shapeFormula x b c d).IsQF :=
  (eq_qf ..).not.inf ((edge_qf ..).not.inf ((edge_qf ..).inf ((edge_qf ..).inf
    ((edge_qf ..).inf ((edge_qf ..).inf (edge_qf ..))))))

/-- Positions 0 to 3 are the named diamond. Positions 4 to 6 complete
the other diamond at the same base. Position 7 is the outside neighbor. -/
def roles (a : Fin 8 → α) : lang.Formula α :=
  shapeFormula (a 0) (a 1) (a 2) (a 3) ⊓
  ((shapeFormula (a 0) (a 4) (a 5) (a 6) ⊓ (eq (a 4) (a 1)).not) ⊓
  (edge (a 2) (a 7) ⊓ ((eq (a 7) (a 0)).not ⊓
    ((eq (a 7) (a 1)).not ⊓ (eq (a 7) (a 3)).not))))

private theorem roles_qf (a : Fin 8 → α) : (roles a).IsQF :=
  (shape_qf ..).inf (((shape_qf ..).inf (eq_qf ..).not).inf
    ((edge_qf ..).inf ((eq_qf ..).not.inf ((eq_qf ..).not.inf (eq_qf ..).not))))

def Witness (G : SimpleGraph V) (w : Fin 8 → V) : Prop :=
  Shape G (w 0) (w 1) (w 2) (w 3) ∧
  (Shape G (w 0) (w 4) (w 5) (w 6) ∧ w 4 ≠ w 1) ∧
  G.Adj (w 2) (w 7) ∧ w 7 ≠ w 0 ∧ w 7 ≠ w 1 ∧ w 7 ≠ w 3

theorem Witness.named {G : SimpleGraph V} {w} (h : Witness G w) :
    Named G (w 0) (w 1) (w 2) (w 3) := ⟨h.1, ⟨_,_,_,h.2.1⟩, _, h.2.2⟩

theorem Named.witness {G : SimpleGraph V} {x b c d} (h : Named G x b c d) :
    ∃ w, Witness G w ∧ w 0 = x ∧ w 1 = b ∧ w 2 = c := by
  obtain ⟨s,⟨b',c',d',s',ne⟩,z,hz⟩ := h
  exact ⟨![x,b,c,d,b',c',d',z], ⟨s,⟨s',ne⟩,hz⟩,rfl,rfl,rfl⟩

private theorem realize_roles (G : SimpleGraph V) (v : α → V) (a : Fin 8 → α) :
    letI := model G
    (roles a).Realize v ↔ Witness G (v ∘ a) := by
  simp only [roles, shapeFormula, Witness, Shape, Formula.realize_inf,
    Formula.realize_not, realize_edge, realize_eq, ne_eq, Function.comp_apply]

noncomputable def pairFormula (i j : Fin k) (u v w : α) : lang.Formula α := by
  classical
  exact if i = j then ⊤ else (eq u v).not ⊓
    (if Cycle.arc k i j then edge u w else (edge u w).not)

private theorem pair_qf (i j : Fin k) (u v w : α) : (pairFormula i j u v w).IsQF := by
  unfold pairFormula
  split
  · exact BoundedFormula.IsQF.top
  · apply (eq_qf ..).not.inf
    split
    · exact edge_qf ..
    · exact (edge_qf ..).not

private theorem realize_pair (G : SimpleGraph V) (a : α → V) (i j : Fin k) (u v w : α) :
    letI := model G
    (pairFormula i j u v w).Realize a ↔
      (i ≠ j → a u ≠ a v ∧ (G.Adj (a u) (a w) ↔ Cycle.arc k i j)) := by
  unfold pairFormula
  split
  · simp_all
  · split <;> simp_all [realize_eq,realize_edge]

/-- One existential tuple of eight vertices per position. The first r
base vertices are constrained by the free variables. -/
noncomputable def test (hr : r ≤ k) : lang.Formula (Fin r) :=
  let a (i : Fin k) (t : Fin 8) : Fin r ⊕ Fin k × Fin 8 := .inr (i,t)
  Formula.iExs (Fin k × Fin 8)
    (Formula.iInf (fun i => roles (a i)) ⊓
      (Formula.iInf (fun i => Formula.iInf (fun j =>
        pairFormula i j (a i 1) (a j 1) (a j 2))) ⊓
      Formula.iInf (fun i => eq (a (Fin.castLE hr i) 0) (.inl i))))

theorem test_existential (hr : r ≤ k) : (test hr).IsExistential := by
  unfold test
  apply close
  exact (all_qf fun _ => roles_qf _).inf
    ((all_qf fun _ => all_qf fun _ => pair_qf ..).inf (all_qf fun _ => eq_qf ..))

theorem realize_test (G : SimpleGraph V) (v : Fin r → V) (hr : r ≤ k) :
    letI := model G
    (test hr).Realize v ↔
      ∃ w : Fin k → Fin 8 → V, (∀ i, Witness G (w i)) ∧
        (∀ i j, i ≠ j → w i 1 ≠ w j 1 ∧ (G.Adj (w i 1) (w j 2) ↔ Cycle.arc k i j)) ∧
        ∀ i, w (Fin.castLE hr i) 0 = v i := by
  simp only [test, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    realize_roles, realize_pair, realize_eq, Function.comp_def, Sum.elim_inr, Sum.elim_inl]
  exact ⟨fun ⟨f,h⟩ => ⟨Function.curry f,h⟩, fun ⟨w,h⟩ => ⟨Function.uncurry w,h⟩⟩

/-- The same construction applies to either literal by choosing its length. -/
theorem realize_literal [Nonempty X] {M : Diagram X Y} {T : Tests X}
    (h : Allowed T M) (ext : Extension T M) (hk : 4 ≤ k) (hr : r ≤ k)
    (P : (Fin r → X) → Prop) (code : ∀ v, T k v ↔ P (v ∘ Fin.castLE hr)) (a : Fin r → X) :
    letI := model M.graph
    (test hr).Realize ((base : X → Vertex X Y) ∘ a) ↔ P a := by
  let := model M.graph
  rw [realize_test M.graph, literal_iff h ext hk hr P code]
  constructor
  · rintro ⟨w,hw,ar,own⟩
    choose f ho hb hc hd using fun i => (M.named_iff (rich ext) ..).mp (hw i).named
    have inj : Function.Injective f := by
      intro i j eq
      by_contra ne
      exact (ar i j ne).1 (by rw [hb,hb,eq])
    refine ⟨f, ⟨inj, ?_⟩, ?_⟩
    · intro i j
      by_cases ne : i = j
      · subst j
        simp [M.irrefl, Cycle.arc]
      rw [← M.arrows (inj.ne ne), ← hb, ← hc]
      exact (ar i j ne).2
    · funext i
      exact Vertex.base.inj ((ho _).symm.trans (own i))
  · rintro ⟨f,hf,rfl⟩
    choose w hw ho hb hc using fun i => (M.named (rich ext) (f i)).witness
    refine ⟨w,hw,fun i j ne => ?_,fun i => ho _⟩
    rw [hb,hb,hc, M.arrows (hf.1.ne ne)]
    exact ⟨fun eq => ne (hf.1 (Vertex.b.inj eq)), hf.2 i j⟩

end VCSimpler.FO.Diamond
