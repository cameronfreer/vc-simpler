module

public import VCSimpler.FO.FacePathData
import VCSimpler.FO.FacePathEntry
import VCSimpler.FO.FacePathWeights

/-! # Runs on the prescribed path

The witness of the first edge determines every edge of a run from
that level on. Every point has finite support, so it becomes visible
at some level. Start levels may vary with the point.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels

open Finset Unsigned Auxiliary Auxiliary.DisjointBlock Prefix
open scoped Classical
noncomputable section

variable {G X : Type} [DecidableEq G] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {n : ℕ}

/-- A run starts at a finite level. Values before the start are ignored.
Each link already witnesses the source edge. -/
structure Run (L : Levels F e) where
  first : ℕ
  edge : ∀ n, Finset (Vert G n)
  link : ∀ n ≥ first, L.Link n (edge n) (edge (n+1))

namespace Run

variable {L : Levels F e} (r : L.Run)

theorem isEdge (hn : r.first ≤ n) : L.Edge n (r.edge n) := by
  obtain ⟨x,hx,a,_⟩ := r.link n hn
  exact ⟨x,hx,a⟩

/-- Recover the point from the first edge alone. -/
def point : X := (r.isEdge (n := r.first) le_rfl).choose

theorem visible (hn : r.first ≤ n) : L.Visible n r.point :=
  L.persist (r.isEdge (n := r.first) le_rfl).choose_spec.1 hn

theorem edge_eq (hn : r.first ≤ n) : r.edge n = L.supportAt n r.point := by
  induction n, hn using Nat.le_induction with
  | base => exact (r.isEdge (n := r.first) le_rfl).choose_spec.2
  | succ n le ih =>
    obtain ⟨x,hx,a,b⟩ := r.link n le
    have eq := L.injective hx (r.visible le) (a.symm.trans ih)
    exact b.trans (congrArg (L.supportAt (n+1)) eq)

theorem edge_nonempty (hn : r.first ≤ n) : (r.edge n).Nonempty := by
  have v := r.visible hn
  obtain ⟨s,sub,tr⟩ := v.2.extend
  obtain ⟨i,_,eq⟩ := mem_map.mp ((F.mem s r.point).mpr sub)
  have P := L.present v.1 s tr
  have pos : 0 < n := (Nat.zero_lt_of_lt i.isLt).trans_le P.bound
  rw [r.edge_eq hn,← eq]
  exact card_pos.mp ((P.card i).symm ▸ (show 0 < width n from
    Nat.mul_pos pos (Nat.factorial_pos _)))

variable (s : L.Run)

/-- Even one common edge suffices to identify the point. -/
theorem edge_eq_iff (hr : r.first ≤ n) (hs : s.first ≤ n) :
    r.edge n = s.edge n ↔ r.point = s.point := by
  rw [r.edge_eq hr,s.edge_eq hs]
  exact ⟨L.injective (r.visible hr) (s.visible hs),congrArg (L.supportAt n)⟩

def EventuallyEq : Prop := ∃ N : ℕ, ∀ n ≥ N, r.edge n = s.edge n

theorem eventuallyEq_iff : r.EventuallyEq s ↔ r.point = s.point := by
  constructor
  · rintro ⟨N,h⟩
    let m := max N (max r.first s.first)
    exact (r.edge_eq_iff s (n := m) (by unfold m; omega) (by unfold m; omega)).mp
      (h m (le_max_left _ _))
  · intro eq
    refine ⟨max r.first s.first,fun n h => ?_⟩
    exact (r.edge_eq_iff s (max_le_iff.mp h).1 (max_le_iff.mp h).2).mpr eq

def eventual (L : Levels F e) : Setoid L.Run where
  r := EventuallyEq
  iseqv := by
    refine ⟨fun a => (a.eventuallyEq_iff a).mpr rfl,?_,?_⟩
    · intro a b h
      exact (b.eventuallyEq_iff a).mpr ((a.eventuallyEq_iff b).mp h).symm
    · intro a b c h k
      exact (a.eventuallyEq_iff c).mpr
        (((a.eventuallyEq_iff b).mp h).trans ((b.eventuallyEq_iff c).mp k))

end Run

variable (L : Levels F e)

theorem eventually_visible (x : X) : ∃ N, ∀ n ≥ N, L.Visible n x := by
  obtain ⟨N,h⟩ := eventually_transversal L.cost e (F.support x)
  refine ⟨max (L.cost 0) N,fun n hn => ?_⟩
  obtain ⟨lo,hi⟩ := max_le_iff.mp hn
  obtain ⟨s,sub,tr⟩ := (h n hi).2
  exact ⟨lo,fun a ha b hb => tr.1 a (sub ha) b (sub hb)⟩

/-- The canonical run for a point starts once its support has separated. -/
def runOf (x : X) : L.Run where
  first := (L.eventually_visible x).choose
  edge n := L.supportAt n x
  link n h := ⟨x,(L.eventually_visible x).choose_spec n h,rfl,rfl⟩

@[simp] theorem runOf_edge (x : X) (n : ℕ) : (L.runOf x).edge n = L.supportAt n x := rfl

@[simp] theorem runOf_point (x : X) : (L.runOf x).point = x := by
  let r := L.runOf x
  have hx : L.Visible r.first x := (L.eventually_visible x).choose_spec _ le_rfl
  exact L.injective (r.visible le_rfl) hx (r.edge_eq le_rfl).symm

theorem nonempty_run_iff : Nonempty L.Run ↔ Nonempty X :=
  ⟨fun ⟨r⟩ => ⟨r.point⟩,fun ⟨x⟩ => ⟨L.runOf x⟩⟩

/-- The quotient relation is literal equality of the edge sequences
from some level on, with no restriction on their starting levels. -/
abbrev Limit := Quotient (Run.eventual L)

def Run.toLimit {L : Levels F e} (r : L.Run) : L.Limit :=
  Quotient.mk (Run.eventual L) r

theorem Run.toLimit_eq_iff {L : Levels F e} (r s : L.Run) :
    r.toLimit = s.toLimit ↔ r.EventuallyEq s :=
  ⟨Quotient.exact,@Quotient.sound L.Run (Run.eventual L) r s⟩

/-- The prescribed path recovers the entire carrier, of any cardinality. -/
def limitEquiv : L.Limit ≃ X where
  toFun := Quotient.lift Run.point (fun r s => (r.eventuallyEq_iff s).mp)
  invFun x := (L.runOf x).toLimit
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ r =>
      exact ((L.runOf r.point).toLimit_eq_iff r).mpr
        (((L.runOf r.point).eventuallyEq_iff r).mpr (L.runOf_point r.point))
  right_inv := L.runOf_point

@[simp] theorem limitEquiv_toLimit (r : L.Run) : L.limitEquiv r.toLimit = r.point := rfl

theorem limitEquiv_symm_apply (x : X) :
    L.limitEquiv.symm x = (L.runOf x).toLimit := rfl

/-- Every sufficiently late level presents the whole finite face and
reads its grade and distinguished row on every list. The threshold
works simultaneously for all lists, including those with repetitions. -/
theorem eventually_face_entries [DecidableEq X] (s : Finset G) :
    ∃ N, ∀ n ≥ N, Presentation n (F.block s) (L.supportAt n ∘ F.pos s) ∧
      ∀ [NeZero n] (b : Fin n → Fin (F.size s)) (i j : ℕ),
        L.Entry n (fun k => L.supportAt n (F.pos s (b k))) i j ↔
          i = (F.block s).grade (TableCode.mask b) ∧
          j = (F.block s).row (TableCode.mask b) (b 0) := by
  obtain ⟨N,h⟩ := L.eventually_face s
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨vis,zero,pres⟩ := h n hn
  refine ⟨pres,?_⟩
  intro nz b i j
  let a := fun k => L.supportAt n (F.pos s (b k))
  have sub : univ.biUnion a ⊆ univ.biUnion (L.supportAt n ∘ F.pos s) :=
    biUnion_subset.mpr fun k _ =>
      subset_biUnion_of_mem (L.supportAt n ∘ F.pos s) (mem_univ (b k))
  have light : mass L.cost e n (univ.biUnion a) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← zero]
    exact mass_le L.cost e le_rfl fun _ hg => sub hg
  rw [L.entry_iff_of_list (x := F.pos s ∘ b) light (fun k => ⟨vis (b k),rfl⟩) i j,
    ← F.atlas.enumerate_eq (F.chart s)]
  simp only [enumerate,TableCode.mask,map_eq_image,image_image,Function.comp_apply]
  rfl

/-- The same presentation and rows are obtained from any representatives
of the limit points in a face, once all those runs have started. -/
theorem eventually_run_entries [DecidableEq X] (s : Finset G)
    (r : Fin (F.size s) → L.Run)
    (hr : ∀ k, L.limitEquiv (r k).toLimit = F.pos s k) :
    ∃ N, ∀ n ≥ N, (∀ k, (r k).first ≤ n) ∧
      Presentation n (F.block s) (fun k => (r k).edge n) ∧
      ∀ [NeZero n] (b : Fin n → Fin (F.size s)) (i j : ℕ),
        L.Entry n (fun k => (r (b k)).edge n) i j ↔
          i = (F.block s).grade (TableCode.mask b) ∧
          j = (F.block s).row (TableCode.mask b) (b 0) := by
  obtain ⟨N,h⟩ := L.eventually_face_entries s
  refine ⟨max N (univ.sup fun k => (r k).first),fun n hn => ?_⟩
  obtain ⟨late,started⟩ := max_le_iff.mp hn
  have le (k) : (r k).first ≤ n :=
    (le_sup (f := fun k => (r k).first) (mem_univ k)).trans started
  have eq (k) : (r k).edge n = L.supportAt n (F.pos s k) :=
    ((r k).edge_eq (le k)).trans (congrArg (L.supportAt n) (hr k))
  refine ⟨le,?_,?_⟩
  · rw [funext eq]
    exact (h n late).1
  · intro nz b i j
    simp only [eq]
    exact (h n late).2 b i j

end
end VCSimpler.FO.FacePool.Levels
