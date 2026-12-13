module

public import Mathlib.Data.Set.Finite.Range

/-! # Detecting whether an earlier comparison exists

The tests of an ordered pair are positive existential diagrams in the
earlier language. Uniformity across structures is expressed by using
the same set of tests on every pair. Only pairs within a structure are
needed for the application. -/

@[expose] public section

namespace VCSimpler.Cuts

open Set

variable {X D : Type*} (q : X → Prop) (L : X → X → Set D)

/-- A diagram that can occur from the upper side to the lower side
cannot be used by any positive comparison. -/
def reversed : Set D := {d | ∃ a b, q a ∧ ¬q b ∧ d ∈ L a b}

def before (x y : X) := ∃ d ∈ L x y, d ∉ reversed q L

theorem before_sound {x y : X} (h : before q L x y) (hx : q x) : q y := by
  obtain ⟨d,hd,safe⟩ := h
  by_contra hy
  exact safe ⟨x,y,hx,hy,hd⟩

/-- The hypotheses express the equality diagram and existential
composition by naming the middle tuple along with the two witnesses. -/
theorem before_preorder
    (diag : ∀ x, ∃ d ∈ L x x, ∀ a b, d ∈ L a b → a = b)
    (pack : ∀ x y z, ∀ d ∈ L x y, ∀ e ∈ L y z,
      ∃ f ∈ L x z, ∀ a b, f ∈ L a b → ∃ c, d ∈ L a c ∧ e ∈ L c b) :
    (∀ x, before q L x x) ∧ (∀ x y z, before q L x y → before q L y z → before q L x z) := by
  constructor
  · intro x
    obtain ⟨d,p,r⟩ := diag x
    refine ⟨d,p,?_⟩
    rintro ⟨a,b,ha,hb,h⟩
    exact hb (r a b h ▸ ha)
  · rintro x y z ⟨d,p,u⟩ ⟨e,r,v⟩
    obtain ⟨f,s,w⟩ := pack x y z d p e r
    refine ⟨f,s,?_⟩
    rintro ⟨a,b,ha,hb,h⟩
    obtain ⟨c,hc,ck⟩ := w a b h
    exact v ⟨c,b,before_sound q L ⟨d,hc,u⟩ ha,hb,ck⟩

/-- Positivity alone suffices for the obstruction. A different
reversed pair is allowed for every individual demand. -/
theorem positive_iff :
    (∃ U : Set D, (∀ x y, ¬q x → q y → ∃ d ∈ L x y, d ∈ U) ∧
      ∀ x y, q x → ¬q y → ∀ d ∈ L x y, d ∉ U) ↔
    ∀ x y, ¬q x → q y → ¬L x y ⊆ reversed q L := by
  constructor
  · rintro ⟨U,hit,safe⟩ x y nx hy sub
    obtain ⟨d,h,k⟩ := hit x y nx hy
    obtain ⟨a,b,ha,hb,r⟩ := sub h
    exact safe a b ha hb d r k
  · intro h
    refine ⟨(reversed q L)ᶜ,fun x y nx hy => Set.not_subset.mp (h x y nx hy),?_⟩
    exact fun x y hx hy d hd k => k ⟨x,y,hx,hy,hd⟩

/-- With finitely many candidate reversed lists, packing arbitrary
finite sets of demands makes a single reversal sufficient. -/
theorem one_reversal {s : Set D} {R : Set (Set D)}
    (fin : R.Finite) (real : ∀ F : Set D, F.Finite → F ⊆ s → ∃ r ∈ R, F ⊆ r) :
    ∃ r ∈ R, s ⊆ r := by
  by_contra no
  have miss (r : R) : ∃ d ∈ s, d ∉ r.val :=
    Set.not_subset.mp (fun h => no ⟨r.val,r.property,h⟩)
  choose f pos neg using miss
  have : Finite R := fin
  obtain ⟨r,hr,le⟩ := real (range f) (finite_range f) (range_subset_iff.mpr pos)
  exact neg ⟨r,hr⟩ (le (mem_range_self (f := f) (⟨r,hr⟩ : R)))

end VCSimpler.Cuts
