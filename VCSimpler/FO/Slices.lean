module

public import VCSimpler.FO.Compact
public import TauCeti.ModelTheory.RelationalConfiguration.Isomorphism
public import TauCeti.SetTheory.Descriptive.Antichain

/-! # Counting a fixed number of unused elements in a compact antichain

Only the ambient antichain has to be closed. There is no regularity
hypothesis on its slices, the exceptional sets, or the cut matches.
-/

@[expose] public section

namespace VCSimpler.FO

open Ordinal Set FirstOrder FirstOrder.Language TauCeti TauCeti.RelationalConfiguration

variable {L : Language.{0,0}} [L.IsRelational]

abbrev Presentation (L : Language.{0,0}) [L.IsRelational] := RelationalConfiguration L ℕ

/-- All relation instances supported by a finite graph, including nullary ones. -/
def Atomic (f : MapGraph) (c d : Presentation L) : Prop :=
  ∀ (n : ℕ) (R : L.Relations n) (x y : Fin n → ℕ), (∀ i, (x i,y i) ∈ f) →
    c.eval (atom R x) = d.eval (atom R y)

theorem atomic_closed {X : Type} [TopologicalSpace X] {c d : X → Presentation L}
    (hc : Continuous c) (hd : Continuous d) (f : MapGraph) :
    IsClosed {p | Atomic f (c p) (d p)} := by
  simp only [Atomic,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_eval _).comp hc) ((continuous_eval _).comp hd)

theorem iso_of_atomic {c d : Presentation L} (e : ℕ ≃ ℕ)
    (h : ∀ f : MapGraph, (∀ p ∈ f, e p.1 = p.2) → Atomic f c d) :
    isoSetoid L ℕ c d := by
  apply isoSetoid_iff_exists_perm_smul_eq.mpr
  refine ⟨e,?_⟩
  ext a
  induction a using Atom.induction_atom with
  | h R y =>
    rw [eval_perm_smul, Atom.map_atom]
    let f : MapGraph := Finset.univ.image (fun i => (e.symm (y i),y i))
    have ok : ∀ p ∈ f, e p.1 = p.2 := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact e.apply_symm_apply _
    exact h f ok _ R _ y fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- A witness can come from any pair in the subset S. At each countable
stage all but countably many members of S admit the empty match with
one another. The slice S itself need not be compact. -/
theorem countable_slice [∀ n, Countable (L.Relations n)]
    {P S : Set (Presentation L)} (closed : IsClosed P)
    (anti : ∀ c ∈ P, ∀ d ∈ P, isoSetoid L ℕ c d → c = d) (sub : S ⊆ P)
    (J : Ordinal.{0} → Presentation L → Presentation L → Set MapGraph)
    (decreasing : ∀ α β, α ≤ β → β < ω₁ → ∀ c ∈ S, ∀ d ∈ S, J β c d ⊆ J α c d)
    (start : ∀ α < ω₁, ∃ B : Set (Presentation L), B.Countable ∧
      ∀ c ∈ S \ B, ∀ d ∈ S \ B, ∅ ∈ J α c d)
    (valid : ∀ α < ω₁, ∀ c ∈ S, ∀ d ∈ S, ∀ f ∈ J α c d, Partial f ∧ Atomic f c d)
    (forth : ∀ α < ω₁, ∀ c ∈ S, ∀ d ∈ S, ∀ f ∈ J (Order.succ α) c d, ∀ a : ℕ,
      ∃ g ∈ J α c d, f ⊆ g ∧ ∃ b, (a,b) ∈ g)
    (back : ∀ α < ω₁, ∀ c ∈ S, ∀ d ∈ S, ∀ f ∈ J (Order.succ α) c d, ∀ b : ℕ,
      ∃ g ∈ J α c d, f ⊆ g ∧ ∃ a, (a,b) ∈ g) :
    S.Countable := by
  classical
  let : CompactSpace P := isCompact_iff_compactSpace.mp closed.isCompact
  have stable (a : Atom L ℕ) : ∃ B : Set (Presentation L), B.Countable ∧
      ∀ c ∈ S \ B, ∀ d ∈ S \ B, c.eval a = d.eval a := by
    by_contra! fail
    let j (α : Ordinal.{0}) : Set MapGraph :=
      {f | ∃ c ∈ S, ∃ d ∈ S, c.eval a ≠ d.eval a ∧ f ∈ J α c d}
    let differ (p : P × P) := p.1.val.eval a ≠ p.2.val.eval a
    let agree (f : MapGraph) : Set (P × P) :=
      {p | differ p ∧ Atomic f p.1.val p.2.val}
    have hc : Continuous (fun p : P × P => p.1.val) := continuous_subtypeVal.comp continuous_fst
    have hd : Continuous (fun p : P × P => p.2.val) := continuous_subtypeVal.comp continuous_snd
    have cl (f) : IsClosed (agree f) := by
      refine IsClosed.inter (s₁ := {p | differ p}) ?_ (atomic_closed hc hd f)
      let z (p : P × P) := (p.1.val.eval a,p.2.val.eval a)
      have cont : Continuous z := ((continuous_eval _).comp hc).prodMk ((continuous_eval _).comp hd)
      exact (isClosed_discrete {p : Bool × Bool | p.1 ≠ p.2}).preimage cont
    have down : Antitone agree := by
      intro f g le p h
      exact ⟨h.1,fun n R x y ok => h.2 n R x y (fun i => le (ok i))⟩
    have dec : ∀ α β, α ≤ β → β < ω₁ → j β ⊆ j α := by
      rintro α β le hb f ⟨c,sc,d,sd,ne,t⟩
      exact ⟨c,sc,d,sd,ne,decreasing α β le hb c sc d sd t⟩
    have empty : ∀ α < ω₁, ∅ ∈ j α := by
      intro α ha
      obtain ⟨B,small,ok⟩ := start α ha
      obtain ⟨c,hc',d,hd',ne⟩ := fail B small
      exact ⟨c,hc'.1,d,hd'.1,ne,ok c hc' d hd'⟩
    have sound : ∀ α < ω₁, ∀ f ∈ j α, Partial f ∧ (agree f).Nonempty := by
      rintro α ha f ⟨c,sc,d,sd,ne,t⟩
      obtain ⟨ok,atf⟩ := valid α ha c sc d sd f t
      exact ⟨ok,⟨⟨c,sub sc⟩,⟨d,sub sd⟩⟩,ne,atf⟩
    obtain ⟨p,e,h⟩ := compact_match agree cl down j dec empty sound (by
      rintro α ha f ⟨c,sc,d,sd,ne,t⟩ x
      obtain ⟨g,hg,fg,z⟩ := forth α ha c sc d sd f t x
      exact ⟨g,⟨c,sc,d,sd,ne,hg⟩,fg,z⟩) (by
      rintro α ha f ⟨c,sc,d,sd,ne,t⟩ y
      obtain ⟨g,hg,fg,z⟩ := back α ha c sc d sd f t y
      exact ⟨g,⟨c,sc,d,sd,ne,hg⟩,fg,z⟩)
    have iso : isoSetoid L ℕ p.1.val p.2.val := iso_of_atomic e (fun f hf => (h f hf).2)
    exact (h ∅ (by simp)).1 (congrArg (fun c : Presentation L => c.eval a)
      (anti _ p.1.property _ p.2.property iso))
  choose B small same using stable
  let E := ⋃ a, B a
  have thin : (S \ E).Subsingleton := by
    intro c hc d hd
    ext a
    exact same a c ⟨hc.1,fun h => hc.2 (mem_iUnion.mpr ⟨a,h⟩)⟩
      d ⟨hd.1,fun h => hd.2 (mem_iUnion.mpr ⟨a,h⟩)⟩
  exact ((countable_iUnion small).union thin.countable).mono fun x hx => by
    by_cases h : x ∈ E
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩

end VCSimpler.FO
