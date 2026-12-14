module

public import VCSimpler.FO.Advance
public import VCSimpler.FO.Twin
public import VCSimpler.FO.Generic

/-! # Isomorphism types of infinite countable systems of admitted blocks -/

@[expose] public section

namespace VCSimpler.FO.Intrinsic.System

open Chart Ordinal Set Cardinal

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {M N P : System ℕ} {ξ : Ordinal.{0}}

def Iso.symm (e : M.Iso N) : N.Iso M where
  toEquiv := e.toEquiv.symm
  names d f := by
    rw [e.names, show (f.trans e.toEquiv.symm.toEmbedding).trans e.toEquiv.toEmbedding = f by
      ext; simp]

def isomorphic : Setoid (System ℕ) where
  r M N := Nonempty (M.Iso N)
  iseqv := {
    refl := fun _ => ⟨⟨Equiv.refl _,fun _ _ => Iff.rfl⟩⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨u⟩ => ⟨⟨e.toEquiv.trans u.toEquiv,
      fun d f => (e.names d f).trans (u.names d _)⟩⟩ }

theorem Iso.reaches (e : M.Iso N) (h : N.Reaches ξ) : M.Reaches ξ := by
  obtain ⟨l,r⟩ := h
  refine ⟨l ∘ e.toEquiv,⟨fun _ => r.visible _,fun {n a f} o => r.law ((e.names a f).mp o)⟩,?_⟩
  intro n m a d f i root ok fit fixed
  obtain ⟨g,hg,eq⟩ := r.receive (f := f.trans e.toEquiv.toEmbedding)
    ⟨(e.names _ _).mp root.1,root.2⟩ ok fit fixed
  refine ⟨g.trans e.toEquiv.symm.toEmbedding,⟨(e.symm.names _ _).mp hg.1,?_⟩,?_⟩
  · intro x
    simpa using hg.2 x
  · change (i.trans g).trans e.toEquiv.symm.toEmbedding = f
    rw [eq]
    ext; simp

abbrev Types := Quotient isomorphic

noncomputable def height (q : Types) : Ordinal.{0} := q.out.last_stage.choose

theorem height_spec (q : Types) :
    height q < ω₁ ∧ q.out.Reaches (height q) ∧ ¬ q.out.Reaches (Order.succ (height q)) :=
  q.out.last_stage.choose_spec

abbrev Key (ξ : Ordinal.{0}) := (Σ n : ℕ, Block n ξ) ⊕ ℕ∞

def Describes (M : System ℕ) (ξ : Ordinal.{0}) (l : ℕ → Stamp) : Key ξ → Prop
  | .inl ⟨_,a⟩ => ∃ f, M.Displays l a f ∧ M.Determines ξ l f
  | .inr k => M.BoundedReceiver ξ l k

theorem Receiver.classify {l : ℕ → Stamp} (r : M.Receiver ξ l)
    (stop : ¬ M.Reaches (Order.succ ξ)) : ∃ k, M.Describes ξ l k := by
  have fin : M.gradeBound ξ l = ⊤ → ¬ M.Resolves ξ l := by
    rintro high ⟨v,legal,eq,x,hx,lo⟩
    exact stop ⟨v,r.advance (high_of_gradeBound_eq_top high) legal eq hx lo⟩
  rcases r.terminal_alternative fin with ⟨A,h⟩ | all
  · exact ⟨.inl ⟨A.size,A.block⟩,A.points,A.shown,h⟩
  · exact ⟨.inr (M.gradeBound ξ l),r.toLegal,fun {m d g} h =>
      (⟨m,d,g,h⟩ : M.View ξ l).grade_le,fun root ok fits => all root fits ok⟩

theorem countable_height (lt : ξ < ω₁) : (height ⁻¹' {ξ}).Countable := by
  classical
  have ct (n) := Chart.countable_at ξ lt n
  let F := {q : Types // height q = ξ}
  have spec (q : F) : q.val.out.Reaches ξ ∧ ¬ q.val.out.Reaches (Order.succ ξ) :=
    Eq.mp (congrArg (fun α => q.val.out.Reaches α ∧ ¬ q.val.out.Reaches (Order.succ α))
      q.property) (height_spec q.val).2
  let l (q : F) := (spec q).1.choose
  have r (q : F) : q.val.out.Receiver ξ (l q) := (spec q).1.choose_spec
  choose k code using fun q => (r q).classify (spec q).2
  have inj : Function.Injective k := by
    intro p q eq
    apply Subtype.ext
    suffices iso : Nonempty (p.val.out.Iso q.val.out) by
      exact (Quotient.out_eq _).symm.trans
        ((Quotient.sound (s := isomorphic) iso).trans (Quotient.out_eq _))
    have x := code p
    rw [eq] at x
    have y := code q
    generalize k q = key at x y
    rcases key with ⟨n,a⟩ | K
    · obtain ⟨_,sx,dx⟩ := x
      obtain ⟨_,sy,dy⟩ := y
      exact ⟨(iso_of_determining (r p) (r q) sx sy dx dy).choose⟩
    · exact iso_of_bounded x y
  exact countable_coe_iff.mp (inj.countable : Countable F)

/-- The system on the surviving classes, before adding the first-order sorts. -/
theorem count_types : #Types = ℵ₁ := by
  have ub (ξ : Ordinal.{0}) (lt : ξ < ω₁) : ∃ q : Types, ξ ≤ height q := by
    obtain ⟨M,h⟩ := Generic.exists_receiver lt
    let q : Types := ⟦M⟧
    obtain ⟨e⟩ : Nonempty (q.out.Iso M) := Quotient.exact (Quotient.out_eq q)
    exact ⟨q,le_of_not_gt fun bad =>
      (height_spec q).2.2 ((e.reaches h).below (Order.succ_le_of_lt bad))⟩
  have : Uncountable Types := by
    rw [uncountable_iff_not_countable]
    intro small
    obtain ⟨β,b,h⟩ := (Set.countable_univ (α := Types)).exists_lt_omega_one_forall_lt
      (r := height) (fun q _ => (height_spec q).1)
    obtain ⟨q,g⟩ := ub β b
    exact g.not_gt (h q (mem_univ _))
  exact TauCeti.mk_eq_aleph_one_of_countable_preimage (r := height)
    (fun q => (height_spec q).1) (fun _ h => countable_height h)

end VCSimpler.FO.Intrinsic.System
