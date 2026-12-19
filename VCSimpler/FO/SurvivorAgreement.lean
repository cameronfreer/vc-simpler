module

public import VCSimpler.FO.AuxiliaryLevelOneOrbitHistory
public import VCSimpler.FO.AuxiliaryCutFinish
public import VCSimpler.FO.GraphRank

/-! # Agreement of level-one representatives before a deletion round -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TauCeti Ordinal
open Unsigned Unsigned.System Unsigned.System.LinearLabels
open scoped Classical

namespace CutLift

variable {M N X Y : Type} [lang.Structure M] [lang.Structure N]
  [DecidableEq X] [DecidableEq Y]
  {s : System X} {t : System Y} {h : Strategy M N s t}

omit [lang.Structure M] [lang.Structure N] in
private theorem append {R S : M → N → Prop} {n} {a : Fin n → M} {b : Fin n → N}
    {x : M} {y : N} (r : ∀ i, R (a i) (b i)) (sub : R ≤ S) (hit : S x y) :
    ∀ i, S (Fin.snoc (α := fun _ => M) a x i) (Fin.snoc (α := fun _ => N) b y i) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using hit
  | cast j => simpa using sub _ _ (r j)

/-- The initial depth of a matched cut is retained throughout the induction.
A successor uses the next label on the old block to copy a larger block. -/
theorem Ready.add_depth (d : ↥(Exceptional.unused M) ≃ ↥(Exceptional.unused N))
    {τ : Ordinal.{0}}
    (base : ∀ (p : Match M N s t), h.good p → ∀ {n} (a : Fin n → M) (b : Fin n → N),
      (∀ i, p.full d (a i) (b i)) → BFEquiv (L := lang) τ n a b)
    {ξ α β : Ordinal.{0}} (left : s.IsHeight α) (right : t.IsHeight β) (hs : ξ ≤ α) (ht : ξ ≤ β)
    {p : Match M N s t} (hp : Ready h ξ p)
    {n} (a : Fin n → M) (b : Fin n → N) (r : ∀ i, p.full d (a i) (b i)) :
    BFEquiv (L := lang) (τ + ξ) n a b := by
  induction ξ using Ordinal.limitRecOn generalizing n p with
  | zero => simpa using base p hp.1 a b r
  | add_one ξ ih =>
    have ls := (lt_add_one ξ).trans_le hs
    have lt := (lt_add_one ξ).trans_le ht
    rw [← add_assoc, BFEquiv.add_one]
    refine ⟨ih ls.le lt.le (hp.restrict (lt_add_one _).le) a b r,?_,?_⟩
    · intro x
      obtain ⟨q,hq,le,y,hit⟩ := hp.forth_of_height left right ls lt d x
      exact ⟨y,ih ls.le lt.le hq _ _ (append r (Match.full_mono le) hit)⟩
    · intro y
      obtain ⟨q,hq,le,x,hit⟩ := hp.back_of_height left right ls lt d y
      exact ⟨x,ih ls.le lt.le hq _ _ (append r (Match.full_mono le) hit)⟩
  | limit ξ lim ih =>
    rw [BFEquiv.limit (isSuccLimit_add τ lim)]
    intro δ lt
    obtain ⟨γ,hγ,le⟩ := (Ordinal.lt_add_iff lim.ne_bot).mp lt
    exact (ih γ hγ (hγ.le.trans hs) (hγ.le.trans ht) (hp.restrict hγ.le) a b r).mono le

end CutLift

namespace LevelOneOrbit

open Finset Survival CutLift CutLift.Concrete

variable {M : Type} [lang.Structure M] [DecidableEq M] {A : Laws M}
  {p : ℕ → M} [DecidableEq (Point A p)] {c : A.order.Cofinal} {hp : MarkedPath p}
  {x y : M}

/-- The two survivors need agree only on the retained labels. The construction
of this cut does not use a global isomorphism of the survivor systems. -/
theorem survivor_cut (r t : Run p) (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    {ξ : Ordinal.{0}} (eq : Copy.marks (system (l := A) c hp) ξ (point A r) =
      Copy.marks (system (l := A) c hp) ξ (point A t)) :
    ∃ C : Cut A A c c hp hp (fixed A), C.view.rel x y ∧
      BlockMatch.Agrees (Copy.marks (system (l := A) c hp) ξ)
        (Copy.marks (system (l := A) c hp) ξ) C.view.block := by
  have a := run_track A hp r hx
  have b := run_track A hp t hy
  obtain ⟨f⟩ := (matching_supports_iff a b (run_edge A r hx) (run_edge A t hy) hx hy).mpr
    (.inr ⟨⟨r,hx⟩,t,hy⟩)
  let s := system (l := A) c hp
  let u (z : Run p) : Fin 1 ↪ Point A p :=
    ⟨fun _ => point A z, fun _ _ _ => Subsingleton.elim _ _⟩
  have one (z : Run p) := Realizes.small (s := s) (marks := Copy.marks s ξ)
    (l := fun _ => Copy.marks s ξ (point A z)) le_rfl (Function.Embedding.refl (Fin 1))
    (u z) (fun _ => rfl)
  let m : BlockMatch s s :=
    ⟨1, u r, u t, (one r).closed, fun B => ((one r).part B).symm.trans ((one t).part B),
      fun B => ((one t).grade B).trans ((one r).grade B).symm,
      fun B i => ((one t).row B i).trans ((one r).row B i).symm⟩
  obtain ⟨C,h,hit⟩ := matching_cut a b hx hy f m (fun _ => r) (fun _ => t)
    (fun _ => rfl) (fun _ => rfl) ⟨0,fun i _ => by
      refine ⟨?_,?_,fun _ => ⟨rfl,rfl⟩⟩ <;> simp [supportAt,m]⟩
  exact ⟨C,hit,h.symm ▸ (show BlockMatch.Agrees (Copy.marks s ξ) (Copy.marks s ξ) m from
    fun _ => eq.symm)⟩

end LevelOneOrbit

end VCSimpler.FO.Auxiliary
