module

public import VCSimpler.FO.TriangleExtension
public import VCSimpler.FO.HubFormulas

/-! # Reading a tuple of centers by an existential adjacency formula

The free variables list the distinct arguments in order of first occurrence.
The test size codes both the equality pattern and the truth value. -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas TrianglePattern

variable {V α : Type} {k r : ℕ}

def triangle (o a b : α) : lang.Formula α :=
  edge o a ⊓ (edge o b ⊓ edge a b)

private theorem triangle_qf (o a b : α) : (triangle o a b).IsQF :=
  (edge_qf ..).inf ((edge_qf ..).inf (edge_qf ..))

/-- The last four witnesses certify that the first position is a center. -/
def roles (t : Fin 7 → α) : lang.Formula α :=
  triangle (t 0) (t 1) (t 2) ⊓ (triangle (t 0) (t 3) (t 4) ⊓
    (triangle (t 0) (t 5) (t 6) ⊓ ((eq (t 5) (t 3)).not ⊓ (eq (t 5) (t 4)).not)))

private theorem roles_qf (t : Fin 7 → α) : (roles t).IsQF :=
  (triangle_qf ..).inf ((triangle_qf ..).inf ((triangle_qf ..).inf
    ((eq_qf ..).not.inf (eq_qf ..).not)))

def Witness (G : SimpleGraph V) (t : Fin 7 → V) : Prop :=
  Tri G (t 0) (t 1) (t 2) ∧ Tri G (t 0) (t 3) (t 4) ∧
    Tri G (t 0) (t 5) (t 6) ∧ t 5 ≠ t 3 ∧ t 5 ≠ t 4

theorem Witness.owner {G : SimpleGraph V} {t : Fin 7 → V} (h : Witness G t) :
    Owner G (t 0) := ⟨_, _, _, _, h.2⟩

private theorem realize_roles (G : SimpleGraph V) (v : α → V) (t : Fin 7 → α) :
    letI := model G
    (roles t).Realize v ↔ Witness G (v ∘ t) := by
  simp only [roles, triangle, Witness, Tri, Formula.realize_inf,
    Formula.realize_not, realize_edge, realize_eq, ne_eq, Function.comp_apply]

def linksFormula (single : Prop) [Decidable single] (a b x y : α) : lang.Formula α :=
  let one (p q s t : α) := edge p s ⊓ ((edge p t).not ⊓ ((edge q s).not ⊓ (edge q t).not))
  let two (s t : α) := edge a s ⊓ (edge b t ⊓ ((edge a t).not ⊓ (edge b s).not))
  if single then
    one a b x y ⊔ (one a b y x ⊔ (one b a x y ⊔ one b a y x))
  else two x y ⊔ two y x

private theorem links_qf (s : Prop) [Decidable s] (a b x y : α) : (linksFormula s a b x y).IsQF := by
  simp only [linksFormula]
  split <;> repeat' first
    | apply BoundedFormula.IsQF.sup
    | apply BoundedFormula.IsQF.inf
    | apply BoundedFormula.IsQF.not
    | exact edge_qf ..

private theorem realize_links (G : SimpleGraph V) (v : α → V) (s : Prop) [Decidable s] (a b x y : α) :
    letI := model G
    (linksFormula s a b x y).Realize v ↔
      Links s {z | G.Adj (v a) z} {z | G.Adj (v b) z} (v x) (v y) := by
  by_cases h : s <;>
    simp [linksFormula, Links, h, realize_edge, and_comm, and_left_comm, and_assoc]

local instance (i j : Fin k) : Decidable (Single i j) := by unfold Single; infer_instance

def pairFormula (i j : Fin k) (t u : Fin 7 → α) : lang.Formula α :=
  if i = j then ⊤ else (eq (t 0) (u 0)).not ⊓
    linksFormula (Single i j) (t 1) (t 2) (u 1) (u 2)

private theorem pair_qf (i j : Fin k) (t u : Fin 7 → α) : (pairFormula i j t u).IsQF := by
  unfold pairFormula
  split
  · exact BoundedFormula.IsQF.top
  · exact (eq_qf ..).not.inf (links_qf ..)

private theorem realize_pair (G : SimpleGraph V) (v : α → V)
    (i j : Fin k) (t u : Fin 7 → α) :
    letI := model G
    (pairFormula i j t u).Realize v ↔ (i ≠ j → v (t 0) ≠ v (u 0) ∧
      Links (Single i j) {z | G.Adj (v (t 1)) z} {z | G.Adj (v (t 2)) z} (v (u 1)) (v (u 2))) := by
  by_cases e : i = j <;> simp [pairFormula, e, realize_eq, realize_links]

noncomputable def test (hr : r ≤ k) : lang.Formula (Fin r) :=
  let a (i : Fin k) (t : Fin 7) : Fin r ⊕ Fin k × Fin 7 := .inr (i,t)
  Formula.iExs (Fin k × Fin 7)
    (Formula.iInf (fun i => roles (a i)) ⊓
      (Formula.iInf (fun i => Formula.iInf (fun j => pairFormula i j (a i) (a j))) ⊓
      Formula.iInf (fun i => eq (a (Fin.castLE hr i) 0) (.inl i))))

theorem test_existential (hr : r ≤ k) : (test hr).IsExistential := by
  unfold test
  apply close
  exact (all_qf fun _ => roles_qf _).inf
    ((all_qf fun _ => all_qf fun _ => pair_qf ..).inf (all_qf fun _ => eq_qf ..))

/-- A diagram of distinct centers with their triangles and prescribed tip adjacencies. -/
def Pattern (G : SimpleGraph V) (c a b : Fin k → V) : Prop :=
  Function.Injective c ∧ (∀ i, Owner G (c i) ∧ Tri G (c i) (a i) (b i)) ∧
    ∀ i j, i ≠ j → Links (Single i j) {z | G.Adj (a i) z} {z | G.Adj (b i) z} (a j) (b j)

theorem realize_test (G : SimpleGraph V) (v : Fin r → V) (hr : r ≤ k) :
    letI := model G
    (test hr).Realize v ↔ ∃ c a b, Pattern G c a b ∧ ∀ i, c (Fin.castLE hr i) = v i := by
  simp only [test, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    realize_roles, realize_pair, realize_eq, Function.comp_def, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨f, h, links, args⟩
    exact ⟨fun i => f (i,0), fun i => f (i,1), fun i => f (i,2),
      ⟨fun i j e => Classical.byContradiction fun n => (links i j n).1 e,
       fun i => ⟨(h i).owner, (h i).1⟩, fun i j n => (links i j n).2⟩, args⟩
  · rintro ⟨c, a, b, ⟨inj, h, links⟩, args⟩
    choose p q s t hw using fun i => (h i).1
    exact ⟨Function.uncurry fun i => ![c i, a i, b i, p i, q i, s i, t i],
      fun i => ⟨(h i).2, hw i⟩, fun i j n => ⟨inj.ne n, links i j n⟩, args⟩

end VCSimpler.FO.TriangleGraph
