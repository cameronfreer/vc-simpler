module

public import VCSimpler.FO.FacePatternData

/-! # A common scheme and all its transversal views -/

@[expose] public section

namespace VCSimpler.FO.FacePool.Patterns

open Finset
open scoped Classical
noncomputable section

variable {I X T K : Type*} [DecidableEq I] [DecidableEq X]
  [Fintype I] [Finite K] (P : Patterns I X T K)
  {p q : T} {A B : Finset X} {c d : P.Case}

def upper (c : P.Case) :=
  univ.filter fun d : P.Case =>
    P.span d.val.2 = P.span c.val.2 ∧ d.val.1 = c.val.1 ∧ c.val.2 ⊆ d.val.2

theorem mem_upper : d ∈ P.upper c ↔
    P.span d.val.2 = P.span c.val.2 ∧ d.val.1 = c.val.1 ∧ c.val.2 ⊆ d.val.2 :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [Fintype I] [Finite K] in
theorem boundary_strict (c : P.Case) : boundaryOf P.supp c.val.2 ⊂ c.val.2 := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun e => ?_⟩
  have h := (P.parent (P.mem_rep c) c.property.2).2
  rw [e] at h
  exact h.2 (Subset.refl _)

/-- Common faces lie on the left. Right indices use only their local
pattern. Their parents are coded in the restriction to the boundary. -/
def scheme : Scheme I P.Case where
  faceSize := P.size
  zero := P.zero
  mono := P.mono
  support c := P.span c.val.2
  partSize c := c.val.2.card
  proper c := c.property.2
  upper := P.upper
  self _ := P.mem_upper.mpr ⟨rfl, rfl, Subset.refl _⟩
  same h := (P.mem_upper.mp h).1
  larger := by
    intro c d h ne
    obtain ⟨_, k, sub⟩ := P.mem_upper.mp h
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub, fun e => ne (Subtype.ext (Prod.ext k e.symm))⟩)
  parent := P.parentCode
  earlier c := by
    rw [parentCode, code_span]
    exact (P.parent (P.mem_rep c) c.property.2).2
  smaller c := by
    rw [parentCode, P.code_size (P.parent (P.mem_rep c) c.property.2).1]
    exact card_lt_card (P.boundary_strict c)

/-- Every other contributing proper case is present in this transversal. -/
theorem complete (e : P.code p A = .inr c) (u : d ∈ P.upper c) :
    ∃ B ∈ P.parts p, P.code p B = .inr d := by
  obtain ⟨rfl, k⟩ := P.code_right.mp e
  obtain ⟨s, l, _⟩ := P.mem_upper.mp u
  have key : P.key p (P.span d.val.2) = d.val.1 := by rw [s, k, l]
  exact ⟨_, P.mem_of_key d key, P.code_right.mpr ⟨rfl, key⟩⟩

def view (p : T) : View P.scheme (P.pts p) (P.parts p) where
  code := P.code p
  inside := P.inside
  single := P.single
  inter := P.inter
  size := P.code_size
  faces s := ⟨_, P.faces p s, (P.code_left (P.faces p s)).mpr rfl⟩
  face_iff := by
    intro A B s a b e
    rw [(P.code_left b).mp e]
    exact (P.face_iff a).trans (by rw [show P.scheme.supp (P.code p A) = P.span A from
      P.code_span p A])
  upper_iff := by
    intro A B c d _ _ e h s
    obtain ⟨rfl, k⟩ := P.code_right.mp e
    obtain ⟨rfl, l⟩ := P.code_right.mp h
    change P.span c.val.2 = P.span d.val.2 at s
    rw [s] at k
    exact ⟨fun sub => P.mem_upper.mpr ⟨s.symm, l.symm.trans k, sub⟩,
      fun u => (P.mem_upper.mp u).2.2⟩
  complete := fun _ e u => P.complete e u
  boundary := by
    intro B c b e
    have h := (P.code_right.mp e).1
    have lt : B.card < P.size (P.span B) := by rw [h]; exact c.property.2
    refine ⟨_, (P.parent b lt).1, P.code_parent e, filter_subset _ _, ?_⟩
    intro x hx hn
    change Sum.elim id (fun d : P.Case => P.span d.val.2) (P.code p {x}) = P.span c.val.2
    rw [code_span, span_single, ← h]
    exact of_not_not fun ne => hn (mem_filter.mpr ⟨hx, ne⟩)

theorem singleton_code (x : X) (h : P.key p (P.supp x) = P.key q (P.supp x)) :
    (P.view p).code {x} = (P.view q).code {x} :=
  P.code_eq (by simpa using h)

theorem singleton_support (p : T) (x : X) :
    P.scheme.supp ((P.view p).code {x}) = P.supp x :=
  (P.code_span p {x}).trans (P.span_single x)

/-- A point code computed without extending the local pattern. -/
def pointCode (k : K) (x : X) : Index I P.Case :=
  if h : P.Valid (k, {x}) then .inr ⟨_, h⟩ else .inl (P.supp x)

theorem code_factor (p : T) (x : X) :
    (P.view p).code {x} = P.pointCode (P.key p (P.supp x)) x := by
  change P.code p {x} = _
  rw [code, span_single, pointCode]

/-- Realization of the abstract inputs of the pool theorem on the finite
case type. Singleton codes factor through the pattern on their own support. -/
theorem realize :
    ∃ (S : Scheme I P.Case) (V : ∀ p, View S (P.pts p) (P.parts p)),
      S.faceSize = P.size ∧
      (∀ p x, S.supp ((V p).code {x}) = P.supp x) ∧
      (∀ p q x, P.key p (P.supp x) = P.key q (P.supp x) →
        (V p).code {x} = (V q).code {x}) :=
  ⟨P.scheme, P.view, rfl, P.singleton_support, fun _ _ x h => P.singleton_code x h⟩

/-- The slot lemma with a local edge function, valid simultaneously for
every transversal. No finiteness assumption on `T` or `X` is needed. -/
theorem simultaneous {n : ℕ} (hn : P.scheme.plan.threshold ≤ n) :
    ∃ (edge : K → X → Finset (Slot n)) (tag : I ↪ Slot n),
      (∀ p, Supports.Block n (fun x => edge (P.key p (P.supp x)) x)
        (P.pts p) (P.parts p) univ .factorial) ∧
      ∀ p x i, tag i ∈ edge (P.key p (P.supp x)) x ↔ i ∈ P.supp x := by
  refine ⟨fun k x => P.scheme.edge hn (P.pointCode k x),
    ⟨P.scheme.tag hn, P.scheme.tag_injective hn⟩, ?_, ?_⟩
  · intro p
    have e : (fun x => P.scheme.edge hn (P.pointCode (P.key p (P.supp x)) x)) =
        (P.view p).edges hn := by
      funext x
      rw [← P.code_factor]
      rfl
    rw [e]
    exact (P.view p).block hn
  · intro p x i
    change P.scheme.tag hn i ∈ P.scheme.edge hn (P.pointCode (P.key p (P.supp x)) x) ↔ _
    rw [← P.code_factor, P.scheme.tag_mem_edge hn, P.singleton_support]

end
end VCSimpler.FO.FacePool.Patterns
