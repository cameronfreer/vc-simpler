module

public import VCSimpler.FO.TriangleLiterals

/-! # Reading an auxiliary first-order theory inside the graph -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.T2

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure HubFormulas

variable {L : Language.{0,0}} [∀ n, Encodable (L.Relations n)] [L.IsRelational]
variable {α X V : Type} {n : ℕ} {G : SimpleGraph V} {u : X → V} [L.Structure X]

/-- All quantified variables range over centers. -/
def next : (α ⊕ Fin (n+1)) → (α ⊕ Fin n) ⊕ Unit
  | .inl a => .inl (.inl a)
  | .inr i => Fin.lastCases (.inr ()) (fun j => .inl (.inr j)) i

def index : L.Term α → α
  | .var a => a
  | .func f _ => isEmptyElim f

omit [∀ n, Encodable (L.Relations n)] in
private theorem term (t : L.Term α) (x : α → X) : t.realize x = x (index t) := by
  cases t with
  | var => rfl
  | func f => exact isEmptyElim f

noncomputable def translate :
    {n : ℕ} → L.BoundedFormula α n → lang.Formula (α ⊕ Fin n)
  | _, .falsum => ⊥
  | _, .equal t s => eq (index t) (index s)
  | _, .rel R t => Formula.relabel (index ∘ t) (literal R true)
  | _, .imp φ ψ => (translate φ).imp (translate ψ)
  | _, .all φ => Formula.iAlls Unit
      ((center (.inr ())).imp (Formula.relabel next (translate φ)))

private theorem next_eq (x : α → X) (z : Fin n → X) (b : X)
    (w : Unit → V) (hb : w () = u b) :
    Sum.elim (u ∘ Sum.elim x z) w ∘ next = u ∘ Sum.elim x (Fin.snoc z b) := by
  funext i
  rcases i with a | i
  · rfl
  · cases i using Fin.lastCases with
    | last => simpa [next] using hb
    | cast j => simp [next]

/-- A reading of the positive atomic tests suffices for translation of formulas. -/
theorem realize_translate (inj : Function.Injective u)
    (own : ∀ a, Owner G a ↔ ∃ x, a = u x)
    (atom : ∀ {k} (R : L.Relations k) (x : Fin k → X),
      letI := model G
      (literal R true).Realize (u ∘ x) ↔ RelMap R x)
    (φ : L.BoundedFormula α n) (x : α → X) (z : Fin n → X) :
    letI := model G
    (translate φ).Realize (u ∘ Sum.elim x z) ↔ φ.Realize x z := by
  let := model G
  induction φ with
  | falsum => exact Iff.rfl
  | equal t s =>
    rw [translate, realize_eq]
    simp only [Function.comp_apply, inj.eq_iff, BoundedFormula.Realize, term]
  | rel R t =>
    rw [translate, Formula.realize_relabel]
    simp only [BoundedFormula.Realize, term]
    exact atom R (Sum.elim x z ∘ (index ∘ t))
  | imp _ _ i j => exact imp_congr (i z) (j z)
  | all φ ih =>
    rw [translate, Formula.realize_iAlls, BoundedFormula.realize_all]
    simp only [Formula.realize_imp, realize_center, Sum.elim_inr, Formula.realize_relabel]
    constructor
    · intro h b
      have ok := h (fun _ => u b) ((own _).mpr ⟨b,rfl⟩)
      rw [next_eq (u := u) x z b (fun _ => u b) rfl] at ok
      exact (ih _).mp ok
    · intro h w hw
      obtain ⟨b,hb⟩ := (own _).mp hw
      rw [next_eq x z b _ hb]
      exact (ih _).mpr (h b)

noncomputable def sentence (φ : L.Sentence) : lang.Sentence :=
  Formula.relabel (Sum.elim Empty.elim Fin.elim0) (translate φ)

theorem realize_sentence (inj : Function.Injective u)
    (own : ∀ a, Owner G a ↔ ∃ x, a = u x)
    (atom : ∀ {k} (R : L.Relations k) (x : Fin k → X),
      letI := model G
      (literal R true).Realize (u ∘ x) ↔ RelMap R x)
    (φ : L.Sentence) :
    letI := model G
    V ⊨ sentence φ ↔ X ⊨ φ := by
  let := model G
  rw [sentence, Sentence.Realize, Formula.realize_relabel]
  refine (Iff.of_eq ?_).trans (realize_translate inj own atom φ default default)
  exact congrArg (translate φ).Realize (Subsingleton.elim _ _)

noncomputable def axioms (S : L.Theory) : lang.Theory :=
  {σ | (∃ n, ∃ R : L.Relations n, σ = exclusive R) ∨ ∃ φ ∈ S, σ = sentence φ}

theorem model_iff (S : L.Theory) [Infinite X] (p : Presents G u (reports L X)) :
    letI := model G
    V ⊨ axioms S ↔ X ⊨ S := by
  let := model G
  have tr (φ : L.Sentence) : V ⊨ sentence φ ↔ X ⊨ φ :=
    realize_sentence p.inj p.owner (fun R x => by simp [read p]) φ
  rw [Theory.model_iff,Theory.model_iff]
  constructor
  · exact fun h φ hφ => (tr φ).mp (h _ (.inr ⟨_,hφ,rfl⟩))
  · intro h σ hσ
    rcases hσ with ⟨n,R,rfl⟩ | ⟨φ,hφ,rfl⟩
    · exact exclusive_of_presents p R
    · exact (tr φ).mpr (h φ hφ)

/-- On an arbitrary graph decode relations on the actual center subtype. -/
@[instance_reducible]
noncomputable def decode (L : Language.{0,0}) [∀ n, Encodable (L.Relations n)] [L.IsRelational]
    (G : SimpleGraph V) : L.Structure {a // Owner G a} where
  funMap f := isEmptyElim f
  RelMap R x := letI := model G
                (literal R true).Realize (Subtype.val ∘ x)

theorem decode_model (S : L.Theory) (G : SimpleGraph V) :
    letI := model G
    letI := decode L G
    V ⊨ axioms S → {x // Owner G x} ⊨ S := by
  let := model G
  let := decode L G
  rw [Theory.model_iff,Theory.model_iff]
  intro h φ hφ
  have own (a : V) : Owner G a ↔ ∃ x : {a // Owner G a}, a = x.val :=
    ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩,fun ⟨x,hx⟩ => hx.symm ▸ x.property⟩
  exact (realize_sentence Subtype.val_injective own (fun _ _ => Iff.rfl) φ).mp
    (h _ (.inr ⟨_,hφ,rfl⟩))

end VCSimpler.FO.TriangleGraph.T2
