module

public import VCSimpler.FO.FaceSeedData
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # The rational order and the marked branch of the initial structure -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels.Placed

open Unsigned Auxiliary

variable {G X : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)] (h : L.Placed)

private def baseSort : Base G → SortTag
  | .ord _ => .order
  | .path i => .nodes i
  | .pt n _ _ => .vertices (n-1)

include h

private theorem sort_eq {s : SortTag} {x : Base G} (hx : InSort s x) : baseSort x = s := by
  cases s with
  | order =>
    obtain ⟨q,rfl⟩ := (h.ord x).mp hx
    rfl
  | nodes i =>
    rw [(h.node i x).mp hx]
    rfl
  | vertices i =>
    obtain ⟨a,rfl⟩ := (h.vert (i+1) x).mp hx
    rfl

/-- The order is the rational summand, with the natural numbers as thresholds. -/
theorem order : OrderLaws (Base G) where
  disjoint _ _ ne _ a b := ne ((h.sort_eq a).symm.trans (h.sort_eq b))
  typed x y xy := by
    obtain ⟨a,b,rfl,rfl,_⟩ := (h.below x y).mp xy
    exact ⟨(h.ord _).mpr ⟨a,rfl⟩,(h.ord _).mpr ⟨b,rfl⟩⟩
  irrefl x xx := by
    obtain ⟨a,b,rfl,eq,lt⟩ := (h.below x x).mp xx
    exact lt.ne (Base.ord.inj eq)
  trans x y z xy yz := by
    obtain ⟨a,b,rfl,rfl,ab⟩ := (h.below x y).mp xy
    obtain ⟨d,c,eq,rfl,dc⟩ := (h.below _ z).mp yz
    obtain rfl := Base.ord.inj eq
    exact (h.below _ _).mpr ⟨_,_,rfl,rfl,ab.trans dc⟩
  linear x y hx hy := by
    obtain ⟨a,rfl⟩ := (h.ord x).mp hx
    obtain ⟨b,rfl⟩ := (h.ord y).mp hy
    rcases lt_trichotomy a b with lt | rfl | gt
    · exact .inr (.inl ((h.below _ _).mpr ⟨a,b,rfl,rfl,lt⟩))
    · exact .inl rfl
    · exact .inr (.inr ((h.below _ _).mpr ⟨b,a,rfl,rfl,gt⟩))
  dense x y xy := by
    obtain ⟨a,b,rfl,rfl,lt⟩ := (h.below x y).mp xy
    obtain ⟨c,ac,cb⟩ := exists_between lt
    exact ⟨.ord c,(h.below _ _).mpr ⟨a,c,rfl,rfl,ac⟩,(h.below _ _).mpr ⟨c,b,rfl,rfl,cb⟩⟩
  noMin x hx := by
    obtain ⟨a,rfl⟩ := (h.ord x).mp hx
    obtain ⟨b,lt⟩ := exists_lt a
    exact ⟨.ord b,(h.below _ _).mpr ⟨b,a,rfl,rfl,lt⟩⟩
  noMax x hx := by
    obtain ⟨a,rfl⟩ := (h.ord x).mp hx
    obtain ⟨b,lt⟩ := exists_gt a
    exact ⟨.ord b,(h.below _ _).mpr ⟨a,b,rfl,rfl,lt⟩⟩
  threshold_mem n x hx := (h.ord x).mpr ⟨n,(h.threshold n x).mp hx⟩
  singleton n := ⟨th G n,(h.threshold n _).mpr rfl,fun x => (h.threshold n x).mp⟩
  increasing n x y hx hy := (h.below x y).mpr
    ⟨n,↑(n+1),(h.threshold n x).mp hx,(h.threshold (n+1) y).mp hy,
      Nat.cast_lt.mpr (Nat.lt_succ_self n)⟩

theorem cofinal : h.order.Cofinal := by
  intro x hx
  obtain ⟨q,rfl⟩ := (h.ord x).mp hx
  obtain ⟨n,lt⟩ := exists_nat_gt q
  refine ⟨n,?_⟩
  rw [(h.threshold n _).mp (h.order.threshold_value n),th,h.below]
  simp [lt.not_gt]

/-- There is exactly one node at each level, so no distinct pair can
require a similarity value. -/
theorem nodes : NodeLaws (Base G) where
  parent_typed n x p par := by
    obtain ⟨a,b⟩ := (h.parent n x p).mp par
    exact ⟨(h.node _ _).mpr a,(h.node _ _).mpr b⟩
  parent n x hx := ⟨.path n,(h.parent n x _).mpr ⟨(h.node _ _).mp hx,rfl⟩,
    fun y hy => ((h.parent n x y).mp hy).2⟩
  similarity_typed n x y u sim := (h.sim n x y u sim).elim
  similarity n x y hx hy ne :=
    (ne (((h.node n x).mp hx).trans ((h.node n y).mp hy).symm)).elim
  symm n x y u sim := (h.sim n x y u sim).elim
  floor n x y u _ sim := (h.sim n x y u sim).elim
  ultrametric n x y _ u _ _ sim := (h.sim n x y u sim).elim
  monotone n x y _ _ u _ _ _ sim := (h.sim (n+1) x y u sim).elim

theorem marks : MarkLaws (Base G) where
  typed n x m := (h.node n x).mpr ((h.marked n x).mp m)
  nonempty n := ⟨.path n,(h.marked n _).mpr rfl⟩
  ball n x y mx ny := by
    have eq := (h.node n y).mp ny
    exact iff_of_true ((h.marked n y).mpr eq) (.inl (((h.marked n x).mp mx).trans eq.symm))
  parent n x y _ par := (h.marked n y).mpr ((h.parent n x y).mp par).2

theorem path : MarkedPath (@Base.path G) :=
  ⟨fun i => (h.marked i _).mpr rfl,fun i => (h.parent i _ _).mpr ⟨rfl,rfl⟩⟩

end VCSimpler.FO.FacePool.Levels.Placed
