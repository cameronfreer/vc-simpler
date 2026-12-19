module

public import VCSimpler.FO.HubTests
public import Mathlib.ModelTheory.Complexity
public import Mathlib.Data.List.OfFn

/-! Existential definitions of hubs and fixed-length links in pure adjacency. -/

@[expose] public section

namespace VCSimpler.FO.HubFormulas

open FirstOrder FirstOrder.Language Subdivision.Links

inductive Rel : ℕ → Type
  | adj : Rel 2

def lang : Language := ⟨fun _ => Empty, Rel⟩

variable {V α β : Type*}

@[instance_reducible]
def model (G : SimpleGraph V) : lang.Structure V where
  funMap f := nomatch f
  RelMap | .adj => fun v => G.Adj (v 0) (v 1)

abbrev adj : lang.Relations 2 := Rel.adj

def edge (x y : α) : lang.Formula α := adj.formula₂ (.var x) (.var y)
def eq (x y : α) : lang.Formula α := Term.equal (.var x) (.var y)

theorem edge_qf (x y : α) : (edge x y).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem eq_qf (x y : α) : (eq x y).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

private theorem exs {n : ℕ} {φ : lang.BoundedFormula α n} (h : φ.IsExistential) :
    φ.exs.IsExistential := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.ex

theorem close [Finite β] {φ : lang.Formula (α ⊕ β)} (h : φ.IsQF) :
    (φ.iExs β).IsExistential := by
  unfold Formula.iExs
  exact exs ((h.relabel _).isExistential)

theorem all_qf [Finite β] {f : β → lang.Formula α}
    (h : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  let _ := Fintype.ofFinite β
  suffices aux : ∀ l : List β, ((l.map f).foldr (· ⊓ ·) ⊤).IsQF from aux _
  intro l
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons i l ih => exact (h i).inf ih

def triple (x a b c : α) : lang.Formula α :=
  edge x a ⊓ (edge x b ⊓ (edge x c ⊓ ((eq a b).not ⊓ ((eq a c).not ⊓ (eq b c).not))))

private theorem triple_qf (x a b c : α) : (triple x a b c).IsQF :=
  (edge_qf ..).inf ((edge_qf ..).inf ((edge_qf ..).inf
    ((eq_qf ..).not.inf ((eq_qf ..).not.inf (eq_qf ..).not))))

noncomputable def hub (x : α) : lang.Formula α :=
  Formula.iExs (Fin 3) (triple (.inl x) (.inr 0) (.inr 1) (.inr 2))

theorem hub_existential (x : α) : (hub x).IsExistential := close (triple_qf ..)

variable (G : SimpleGraph V)

theorem realize_edge (v : α → V) (x y : α) :
    letI := model G
    (edge x y).Realize v ↔ G.Adj (v x) (v y) := by
  let := model G
  rw [edge, Formula.realize_rel₂]
  rfl

theorem realize_eq (v : α → V) (x y : α) :
    letI := model G
    (eq x y).Realize v ↔ v x = v y := by
  let := model G
  rw [eq, Formula.realize_equal]
  rfl

theorem realize_hub (v : α → V) (x : α) :
    letI := model G
    (hub x).Realize v ↔ Hub G (v x) := by
  simp only [hub, Formula.realize_iExs, triple, Formula.realize_inf, realize_edge,
    Formula.realize_not, realize_eq, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨f, h⟩
    exact ⟨f 0, f 1, f 2, h⟩
  · rintro ⟨a, b, c, h⟩
    exact ⟨![a,b,c], h⟩


def avoid (x : α) : List α → lang.Formula α
  | [] => ⊤
  | y :: ys => (eq x y).not ⊓ avoid x ys

def path : List α → lang.Formula α
  | x :: y :: ys => avoid x (y :: ys) ⊓ (edge x y ⊓ path (y :: ys))
  | _ => ⊤

private theorem avoid_qf (x : α) (l : List α) : (avoid x l).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons y ys ih => exact (eq_qf x y).not.inf ih

private theorem path_qf (l : List α) : (path l).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons x xs ih =>
    cases xs with
    | nil => exact BoundedFormula.IsQF.top
    | cons y ys => exact (avoid_qf x (y :: ys)).inf ((edge_qf x y).inf ih)

private theorem realize_avoid (v : α → V) (x : α) (l : List α) :
    letI := model G
    (avoid x l).Realize v ↔ v x ∉ l.map v := by
  induction l with
  | nil => simp [avoid]
  | cons y ys ih =>
    simp only [avoid, Formula.realize_inf, Formula.realize_not, realize_eq, ih,
      List.map_cons, List.mem_cons, not_or]

private theorem realize_path (v : α → V) (l : List α) :
    letI := model G
    (path l).Realize v ↔ (l.map v).Nodup ∧ (l.map v).IsChain G.Adj := by
  induction l with
  | nil => simp [path]
  | cons x xs ih =>
    cases xs with
    | nil => simp [path]
    | cons y ys =>
      rw [path]
      simp only [Formula.realize_inf, realize_avoid, realize_edge, ih, List.map_cons,
        List.nodup_cons, List.isChain_cons_cons]
      tauto

abbrev Witness (n : ℕ) := Fin 3 ⊕ Fin 3 ⊕ Fin (n+1)

def matrix (n : ℕ) (x y : α) : lang.Formula (α ⊕ Witness n) :=
  let a : Fin 3 → α ⊕ Witness n := fun i => Sum.inr (Sum.inl i)
  let b : Fin 3 → α ⊕ Witness n := fun i => Sum.inr (Sum.inr (Sum.inl i))
  let p : Fin (n+1) → α ⊕ Witness n := fun i => Sum.inr (Sum.inr (Sum.inr i))
  triple (.inl x) (a 0) (a 1) (a 2) ⊓ (triple (.inl y) (b 0) (b 1) (b 2) ⊓
    (eq (p 0) (.inl x) ⊓ (eq (p (Fin.last n)) (.inl y) ⊓ path (List.ofFn p))))

/-- Two triples of neighbours and a simple path, all quantified in one block. -/
noncomputable def link (n : ℕ) (x y : α) : lang.Formula α :=
  Formula.iExs (Witness n) (matrix n x y)

theorem link_existential (n : ℕ) (x y : α) : (link n x y).IsExistential := by
  apply close
  unfold matrix
  exact (triple_qf ..).inf ((triple_qf ..).inf ((eq_qf ..).inf
    ((eq_qf ..).inf (path_qf _))))


private theorem as_tuple {m : ℕ} (l : List V) (h : l.length = m) :
    ∃ f : Fin m → V, List.ofFn f = l := by
  subst m
  exact ⟨l.get, List.ofFn_get l⟩

/-- The fixed-length formula recovers precisely the graph-only link test. -/
theorem realize_link (v : α → V) (n : ℕ) (x y : α) :
    letI := model G
    (link n x y).Realize v ↔ LinkTest G n (v x) (v y) := by
  simp only [link, Formula.realize_iExs, matrix, triple, Formula.realize_inf, realize_edge,
    Formula.realize_not, realize_eq, realize_path, Sum.elim_inl, Sum.elim_inr,
    List.map_ofFn, Function.comp_def, linkTest_iff_list]
  constructor
  · rintro ⟨w, hx, hy, h0, hn, nd, chain⟩
    let p : Fin (n+1) → V := fun i => w (.inr (.inr i))
    have h : List.ofFn p ≠ [] := by simp
    exact ⟨⟨w (.inl 0), w (.inl 1), w (.inl 2), hx⟩,
      ⟨w (.inr (.inl 0)), w (.inr (.inl 1)), w (.inr (.inl 2)), hy⟩,
      List.ofFn p, h, List.length_ofFn, (List.head_ofFn h).trans h0,
      (List.getLast_ofFn_succ p).trans hn, nd, chain⟩
  · rintro ⟨⟨a,b,c,hx⟩, ⟨d,e,f,hy⟩, l, h, len, h0, hn, nd, chain⟩
    obtain ⟨p, rfl⟩ := as_tuple l len
    exact ⟨Sum.elim ![a,b,c] (Sum.elim ![d,e,f] p), hx, hy,
      (List.head_ofFn h).symm.trans h0, (List.getLast_ofFn_succ p).symm.trans hn, nd, chain⟩

end VCSimpler.FO.HubFormulas
