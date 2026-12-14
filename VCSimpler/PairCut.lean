module

public import VCSimpler.EarlyTest
public import Mathlib.Data.Fintype.Option

/-! # Retagging the ordered positions on genuine pairs

In a finite diagram the order of the positions is represented by natural
numbers. These numbers are witnesses to consistency and are not part of
the language. The symbol (x,x) names a vertex, (x,y) with x ≠ y an edge.
Comparisons off genuine supports are arbitrary. Bits on genuine edges
respect tied positions for every source, including sources later demoted.
-/

@[expose] public section

namespace VCSimpler.PairCut

open Set
open scoped Classical

structure Table (I : Type) where
  color : I → I → Fin 3
  cmp : I → I → I → I → Prop
  bit : I → I → I → Prop

variable {I J : Type}

def Table.pull (a : Table J) (f : I → J) : Table I :=
  ⟨fun x y => a.color (f x) (f y),
   fun x y z w => a.cmp (f x) (f y) (f z) (f w),
   fun d x y => a.bit (f d) (f x) (f y)⟩

structure Legal (a : Table I) (Q : Set I) (p : I → I → ℕ) : Prop where
  diag : ∀ x, a.color x x = 0
  noLoop : ∀ d x, ¬a.bit d x x
  outgoing : ∀ x ∈ Q, ∀ y, a.color x y = if y ∈ Q ∧ p y y < p x x then 1 else 0
  symm : ∀ x ∈ Q, ∀ y ∈ Q, p x y = p y x
  vertex : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, p x x = p y z → x = y ∧ x = z
  compare : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ∀ w ∈ Q, a.cmp x y z w ↔ p x y < p z w
  bits : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ∀ w ∈ Q, x ≠ y → z ≠ w → p x y = p z w →
    ∀ d, a.bit d x y ↔ a.bit d z w

variable {a : Table I} {Q R : Set I} {p : I → I → ℕ}

/-- All surviving restrictions on the ternary and quaternary tables are
inherited. Only the outgoing color rule needs initiality. -/
theorem Legal.retag (h : Legal a Q p) (sub : R ⊆ Q)
    (init : ∀ x ∈ R, ∀ y ∈ Q, p y y < p x x → y ∈ R) : Legal a R p := by
  refine ⟨h.diag,h.noLoop,?_,fun x hx y hy => h.symm x (sub hx) y (sub hy),
    fun x hx y hy z hz => h.vertex x (sub hx) y (sub hy) z (sub hz),
    fun x hx y hy z hz w hw => h.compare x (sub hx) y (sub hy) z (sub hz) w (sub hw),
    fun x hx y hy z hz w hw => h.bits x (sub hx) y (sub hy) z (sub hz) w (sub hw)⟩
  intro x hx y
  rw [h.outgoing x (sub hx)]
  have e : (y ∈ Q ∧ p y y < p x x) ↔ y ∈ R ∧ p y y < p x x :=
    ⟨fun z => ⟨init x hx y z.1 z.2,z.2⟩,fun z => ⟨sub z.1,z.2⟩⟩
  simp only [e]

/-- An indexed finite extension with no marks in its language. -/
structure Test (I : Type) where
  carrier : Type
  finite : Finite carrier
  f : I → carrier
  inj : Function.Injective f
  table : Table carrier

def allows (a : Table I) (Q : Set I) (e : Test I) :=
  e.table.pull e.f = a ∧ ∃ U p, Legal e.table U p ∧ ∀ i, e.f i ∈ U ↔ i ∈ Q

/-- Exactly the diagrams requested by the extension scheme. -/
def requested (a : Table I) (Q : Set I) (e : Test I) :=
  e.table.pull e.f = a ∧ ∃ U p, Legal e.table U p ∧ (∀ i, e.f i ∈ U ↔ i ∈ Q) ∧
    ∀ x ∈ U, ∃ i ∈ Q, p x x ≤ p (e.f i) (e.f i)

theorem requested_allows {e : Test I} (h : requested a Q e) : allows a Q e := by
  obtain ⟨eq,U,r,v,w,_⟩ := h
  exact ⟨eq,U,r,v,w⟩

/-- The target needs to satisfy the vertex coloring rule for its own
order. The initial segment property then follows from the common colors. -/
theorem restrict_request (h : Legal a R p) (sub : R ⊆ Q) {e : Test I}
    (ok : allows a Q e) : requested a R e := by
  obtain ⟨eq,U,r,v,w⟩ := ok
  let V := {x | x ∈ U ∧ ∃ i ∈ R, r x x ≤ r (e.f i) (e.f i)}
  have small : V ⊆ U := fun _ hx => hx.1
  have down : ∀ x ∈ V, ∀ y ∈ U, r y y < r x x → y ∈ V := by
    rintro x ⟨_,i,hi,le⟩ y hy lt
    exact ⟨hy,i,hi,lt.le.trans le⟩
  refine ⟨eq,V,r,v.retag small down,?_,fun _ hx => hx.2⟩
  intro j
  refine ⟨?_,fun hj => ⟨(w j).mpr (sub hj),j,hj,le_rfl⟩⟩
  rintro ⟨hj,i,hi,le⟩
  rcases le.eq_or_lt with eij | lt
  · have same := (v.vertex _ hj _ ((w i).mpr (sub hi)) _ ((w i).mpr (sub hi)) eij).1
    exact e.inj same ▸ hi
  · have one : a.color i j = 1 := by
      rw [← eq]
      exact (v.outgoing _ ((w i).mpr (sub hi)) _).trans (ite_eq_left ⟨hj,lt⟩)
    rw [h.outgoing i hi] at one
    split at one
    · exact ‹j ∈ R ∧ _›.1
    · contradiction

/-- A single fresh ordinary point witnesses the positive color-two test
at any ordinary vertex. -/
theorem exposes [Finite I] (h : Legal a Q p) {x : I} (hx : x ∉ Q) :
    ∃ e : Test I, allows a Q e ∧ ∃ y, e.table.color (e.f x) y = 2 := by
  classical
  let b : Table (Option I) :=
    ⟨fun i j => match i,j with
      | some u,some v => a.color u v
      | some u,none => if u = x then 2 else 0
      | none,_ => 0,
     fun i j k l => match i,j,k,l with
      | some u,some v,some w,some z => a.cmp u v w z
      | _,_,_,_ => False,
     fun i j k => match i,j,k with
      | some u,some v,some w => a.bit u v w
      | _,_,_ => False⟩
  let e : Test I := ⟨Option I,inferInstance,some,Option.some_injective I,b⟩
  let U := some '' Q
  let r : Option I → Option I → ℕ := fun i j => match i,j with
    | some u,some v => p u v
    | _,_ => 0
  refine ⟨e,⟨rfl,U,r,?_,fun i => by simp [e,U]⟩,none,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rintro (_ | u)
      · rfl
      · exact h.diag u
    · rintro (_ | d) (_ | u)
      · exact id
      · exact id
      · exact id
      · exact h.noLoop d u
    · rintro _ ⟨u,hu,rfl⟩ (_ | v)
      · have ne : u ≠ x := fun z => hx (z ▸ hu)
        simp [e,b,ne,U]
      · simpa [e,b,U,r] using h.outgoing u hu v
    · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
      exact h.symm u hu v hv
    · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ t
      obtain ⟨l,m⟩ := h.vertex u hu v hv w hw t
      exact ⟨congrArg some l,congrArg some m⟩
    · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ _ ⟨z,hz,rfl⟩
      exact h.compare u hu v hv w hw z hz
    · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ _ ⟨z,hz,rfl⟩ ne ne' t (_ | d)
      · exact Iff.rfl
      · exact h.bits u hu v hv w hw z hz (fun f => ne (congrArg some f))
          (fun f => ne' (congrArg some f)) t d
  · simp [e,b]

/-- Reverse inclusion of genuine supports exactly computes inclusion
of the old existential lists on a common atomic diagram. -/
theorem list_inclusion_iff [Finite I] {r : I → I → ℕ} (h : Legal a Q p) (k : Legal a R r) :
    (∀ e, allows a Q e → requested a R e) ↔ R ⊆ Q := by
  refine ⟨fun le x hx => ?_,fun sub _ => restrict_request k sub⟩
  by_contra no
  obtain ⟨e,ok,y,hy⟩ := exposes h no
  obtain ⟨_,U,s,v,w⟩ := requested_allows (le e ok)
  rw [v.outgoing _ ((w x).mpr hx)] at hy
  split at hy <;> contradiction

/-- A possible last genuine vertex carries no free atomic information.
These are all the relation symbols on a one-element support. -/
theorem genuine_singleton (h : Legal a Q p) (x : I) (hx : x ∈ Q) :
    a.color x x = 0 ∧ ¬a.cmp x x x x ∧ ¬a.bit x x x :=
  ⟨h.diag x,fun t => (lt_irrefl _) ((h.compare x hx x hx x hx x hx).mp t),h.noLoop x x⟩

/-- Two placements preserving the tables and dropping an end segment
of genuine vertices suffice to rule out every positive separator.
The hypotheses on L are exactly the supply rule and legality. -/
theorem no_comparison {X : Type} (q : X → Prop) (L : X → X → Set (Test I))
    {x y u v : X} (nx : ¬q x) (hy : q y) (hu : q u) (nv : ¬q v)
    (source : ∀ e ∈ L x y, allows a Q e)
    (target : ∀ e, requested a R e → e ∈ L u v)
    (h : Legal a R p) (sub : R ⊆ Q) :
    ¬∃ U : Set (Test I), (∀ b c, ¬q b → q c → ∃ e ∈ L b c, e ∈ U) ∧
        ∀ b c, q b → ¬q c → ∀ e ∈ L b c, e ∉ U := by
  intro sep
  apply (Cuts.positive_iff q L).mp sep x y nx hy
  exact fun e he => ⟨u,v,hu,nv,target e (restrict_request h sub (source e he))⟩

end VCSimpler.PairCut
