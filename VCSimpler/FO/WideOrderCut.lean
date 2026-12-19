module

public import VCSimpler.FO.WideOrderDiagram
public import VCSimpler.FO.AuxiliaryNearSupply

/-! # Exceptional matches over finite order maps

The top near pair gives comparison centers by descending along parents.
Each finite cut value is then a similarity already in the closed diagram.
Thus no additional order choices are needed to recover the cuts.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.WideOrder

open FirstOrder FirstOrder.Language Restriction

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  {o : OrderLaws M} {p : OrderLaws N} {A : Laws M} {B : Laws N}
  {i h : ℕ} {x : M} {y : N} {P Q : Set M} {f : P → N}

def CutAgreement (e : WideOrder o p) (i : ℕ) (x : M) (y : N) : Prop :=
  (Near i x ∧ Near i y) ∨ ∃ a b, e.rel a b ∧ HasCutValue o i x a ∧ HasCutValue p i y b

namespace CutAgreement

theorem symm {e : WideOrder o p} (h : e.CutAgreement i x y) : e.symm.CutAgreement i y x := by
  rcases h with a | ⟨u,v,r,b,c⟩
  · exact .inl a.symm
  · exact .inr ⟨v,u,r,c,b⟩

theorem mono {e d : WideOrder o p} (h : e.CutAgreement i x y) (le : e ≤ d) :
    d.CutAgreement i x y := by
  rcases h with a | ⟨u,v,r,b,c⟩
  · exact .inl a
  · exact .inr ⟨u,v,le r,b,c⟩

variable (A : Laws M) (B : Laws N) {e : WideOrder A.order B.order}

theorem near_iff (h : e.CutAgreement i x y) : Near i x ↔ Near i y := by
  rcases h with ⟨a,b⟩ | ⟨_,_,_,a,b⟩
  · exact iff_of_true a b
  · exact iff_of_false (a.not_near A.nodes A.marks) (b.not_near B.nodes B.marks)

theorem value_iff (h : e.CutAgreement i x y) {u : M} {v : N} (r : e.rel u v) :
    HasCutValue A.order i x u ↔ HasCutValue B.order i y v := by
  rcases h with ⟨a,b⟩ | ⟨s,t,w,a,b⟩
  · exact iff_of_false (fun z => z.not_near A.nodes A.marks a)
      (fun z => z.not_near B.nodes B.marks b)
  constructor
  · intro z
    rwa [(e.pair r w).mp (z.unique a A.nodes A.marks)]
  · intro z
    rwa [(e.pair r w).mpr (z.unique b B.nodes B.marks)]

theorem projected_iff (h : e.CutAgreement i x y) (j : ℕ) :
    Projected i j x ↔ Projected i j y := by
  by_cases ij : i ≤ j
  · rcases h with ⟨a,b⟩ | ⟨_,_,r,a,b⟩
    · exact iff_of_true (a j ij) (b j ij)
    rw [a.projected_iff A.nodes A.marks A.childSupply ij,
      b.projected_iff B.nodes B.marks B.childSupply ij,e.lt_point r]
  exact iff_of_false (fun a => ij a.le) (fun b => ij b.le)

theorem marked_iff (h : e.CutAgreement i x y) : Marked i x ↔ Marked i y := by
  rcases h with ⟨a,b⟩ | ⟨_,_,r,a,b⟩
  · exact iff_of_true (a.marked A.marks) (b.marked B.marks)
  rw [a.marked_iff A.nodes A.marks A.childSupply,b.marked_iff B.nodes B.marks B.childSupply,
    e.lt_point r]

end CutAgreement

/-- The local analogue of `Exceptional.Match`. -/
structure Match (A : Laws M) (B : Laws N) (e : WideOrder A.order B.order)
    (h : ℕ) (P : Set M) (f : P → N) : Prop where
  closed : ClosedThrough (h+1) P
  matched : (diagram (h+1) (Subtype.val : P → M)).Matches f
  orders : e.Agrees f
  cuts : ∀ a : P, ∀ i ≤ h, Node i a.val → e.CutAgreement i a.val (f a)

variable {e d : WideOrder A.order B.order}

theorem Match.mono (m : Match A B e h P f) (le : e ≤ d) : Match A B d h P f :=
  ⟨m.closed,m.matched,m.orders.mono le,fun a j hj n => (m.cuts a j hj n).mono le⟩

theorem Match.order_eq (m : Match A B e h P f) (a : P) {u : M} {v : N} (r : e.rel u v) :
    a.val = u ↔ f a = v :=
  m.orders.order_eq m.matched a r

/-- A near center first detects near nodes, then witnesses each finite
value at a level chosen for that particular value. -/
theorem cut_of_near (A : Laws M) (B : Laws N) {e : WideOrder A.order B.order}
    (cl : ClosedThrough h P) (mf : (diagram h (Subtype.val : P → M)).Matches f)
    (agree : e.Agrees f) (hi : i < h) (a z : P)
    (na : Node i a.val) (nz : Near i z.val) (nf : Near i (f z)) :
    e.CutAgreement i a.val (f a) := by
  have transport (t : M) (s : Similarity i a.val z.val t) :
      ∃ u, e.rel t u ∧ Similarity i (f a) (f z) u := by
    let b : P := ⟨t,cl.similarity i hi _ a.property _ z.property _ s⟩
    have v := (similarity_iff h (Subtype.val : P → M) i a z b).mpr ⟨hi,s⟩
    rw [eq_diagram rfl mf] at v
    exact ⟨_,agree b (A.nodes.similarity_typed _ _ _ _ s).2.2.2,
      ((similarity_iff h f i a z b).mp v).2⟩
  by_cases near : Near i a.val
  · refine .inl ⟨near,?_⟩
    by_cases eq : a.val = z.val
    · rw [show a = z from Subtype.ext eq]
      exact nf
    obtain ⟨t,s⟩ := (A.nodes.similarity _ _ _ na nz.node eq).exists
    obtain ⟨u,r,v⟩ := transport t s
    exact (nf.ball_iff B.order B.nodes B.marks B.childSupply _).mpr
      ⟨(B.nodes.similarity_typed _ _ _ _ v).1,.inr ⟨u,B.nodes.symm _ _ _ _ v,
        fun k => (e.point_lt r k).mpr (near.similarity_upper nz A.order A.nodes A.marks s k)⟩⟩
  obtain ⟨t,ht,_⟩ := existsUnique_cutValue A.order A.nodes A.marks A.childSupply na near
  obtain ⟨m,_,w⟩ := ht
  have v := w.value
  obtain ⟨u,r,s⟩ := transport t
    (v.similarity A.nodes A.marks (nz _ w.projected.le) w.below)
  exact .inr ⟨t,u,r,v,m,f z,nf _ w.projected.le,s,(e.lt_point r _).mpr w.below⟩

/-- Recover all exceptional data directly from the pointed finite diagram. -/
theorem of_near (A : Laws M) (B : Laws N) {e : WideOrder A.order B.order}
    (cl : ClosedThrough (h+1) P) (mf : (diagram (h+1) (Subtype.val : P → M)).Matches f)
    (agree : e.Agrees f) (z : P) (nz : Near h z.val) (nf : Near h (f z)) :
    Match A B e h P f := by
  have down (i j : ℕ) (ij : i ≤ j) : j ≤ h → ∀ a : P, Near j a.val → Near j (f a) →
      ∃ u : P, Near i u.val ∧ Near i (f u) := by
    induction j,ij using Nat.le_induction with
    | base => exact fun _ a b c => ⟨a,b,c⟩
    | succ j _ ih =>
      intro hj a b c
      obtain ⟨t,par⟩ := (A.nodes.parent j a.val b.node).exists
      have lt := Nat.lt_succ_of_le hj
      let u : P := ⟨t,cl.parent j lt _ a.property _ par⟩
      have v := (parent_iff (h+1) (Subtype.val : P → M) j a u).mpr ⟨lt,par⟩
      rw [eq_diagram rfl mf] at v
      have fp := ((parent_iff _ f j a u).mp v).2
      exact ih (by omega) u (b.parent A.nodes A.marks par) (c.parent B.nodes B.marks fp)
  refine ⟨cl,mf,agree,?_⟩
  intro a i hi n
  obtain ⟨u,b,c⟩ := down i h hi le_rfl z nz nf
  exact cut_of_near A B cl mf agree (Nat.lt_succ_of_le hi) a u n b c

/-- Match a finite closed request over a matched near pair, allowing the
order map to grow. The closed image can be used in the reverse direction. -/
theorem extend_below_near (A : Laws M) (B : Laws N) {e : WideOrder A.order B.order}
    (co : A.order.Cofinal) (fin : Q.Finite) (sub : P ⊆ Q) (root : ClosedThrough (h+1) P)
    (closed : ClosedThrough (h+1) Q) (keep : ∀ x ∈ Q, Retained (h+1) x)
    (mf : (diagram (h+1) (Subtype.val : P → M)).Matches f) (agree : e.Agrees f)
    (z : P) (nz : Near h z.val) (nf : Near h (f z)) :
    ∃ (d : WideOrder A.order B.order) (g : Q → N), e ≤ d ∧ Match A B d h Q g ∧
      (∀ a : P, g ⟨a.val,sub a.property⟩ = f a) ∧ ClosedThrough (h+1) (Set.range g) := by
  obtain ⟨d,g,le,mg,old,og,cg⟩ := extend_many A B co (Nat.succ_pos h) fin sub root closed
    keep mf agree
  refine ⟨d,g,le,of_near A B closed mg og ⟨z.val,sub z.property⟩ nz ?_,old,cg⟩
  rwa [old z]

end VCSimpler.FO.Auxiliary.WideOrder
