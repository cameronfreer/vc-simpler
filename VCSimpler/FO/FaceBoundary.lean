module

public import VCSimpler.FO.FaceBoundaryPieces
public import VCSimpler.FO.FaceCompletion

/-! # Constructing the provisional boundary for request completion -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds Completion
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J] {n : ℕ} {T : Diagram ℕ X}
  {I : Finset ℕ} {f : Fin n ↪ X} {l : Fin n → Mark J} {C B : Finset X}


open FaceCompletion

namespace Pieces
variable (b : Pieces T I f l)

def provisional : Data (Fin n) := face b.ready b.legal b.retained b.roots f b.cover

theorem laws : Laws b.provisional :=
  face_laws b.ready b.legal b.retained b.roots b.cover

theorem labelled : Labelled b.provisional l := by
  apply of_whole b.laws
  intro i
  unfold provisional
  apply face_legal
  have w := (valid_plan b.ready b.legal b.ideal b.roots).records b.ready.coherent b.ideal b.legal i
  have sub (U : Finset (Fin n)) : U.map f ⊆ T.carrier I := mapped b.cover _
  rw [restrict_self (r := (labels l f).cut i) (fun t => sub (seq l i t)),
    inter_eq_left.mpr (show (labels l f).mask i ⊆ T.carrier I from sub (mask l i))] at w
  exact w

theorem same (sub : C ⊆ T.carrier I) (src : Old T (labels l f) I C) :
    Union.SameOn T.data (place b.provisional f) C := by
  have unpack {B} (h : B ⊆ C) : B ⊆ univ.map f := by rw [b.cover]; exact h.trans sub
  constructor
  · intro B h
    obtain ⟨A,_,rfl⟩ := subset_map_iff.mp (unpack h)
    rw [place_part]; exact Iff.rfl
  · intro B h
    obtain ⟨A,_,rfl⟩ := subset_map_iff.mp (unpack h)
    rw [place_grade]; exact (b.agreed src h).1.symm
  intro B h x hx
  obtain ⟨A,_,rfl⟩ := subset_map_iff.mp (unpack h)
  have cuts (t) : (place b.provisional f).cuts (A.map f) t = T.data.cuts (A.map f) t := by
    rw [place_cuts]
    exact (face_cuts b.ready b.legal b.retained b.roots b.cover A t).trans
      (congrFun (b.agreed src h).2 t)
  have test (t : ℕ) : t ≤ (place b.provisional f).row (A.map f) x ↔
      t ≤ T.data.row (A.map f) x := by
    simpa only [Data.cuts,mem_filter,hx,true_and] using
      Iff.of_eq (congrArg (fun W => x ∈ W) (cuts t))
  exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)

include b in
theorem strict {m : ℕ} (e : Fin m ↪ Fin n) (lt : m < n) :
    univ.map (e.trans f) ⊂ T.carrier I := by
  rw [← b.cover,← map_map]
  refine ⟨map_subset_map.mpr (subset_univ _),fun rev => ?_⟩
  have le := card_le_card rev
  simp only [card_map,card_univ,Fintype.card_fin] at le
  exact lt.not_ge le

theorem proper (m : ℕ) (lt : m < n) (q : Data (Fin m)) (e : Embedding q b.provisional) :
    Admissible q := by
  have sm := b.strict e.toEmbedding lt
  have a : T.data.part (univ.map (e.toEmbedding.trans f)) := by
    rw [← map_map]; exact e.image_part
  have h := b.proper_enum _ a sm
  have eq := (b.same sm.1 (b.old _ a sm)).enumerate_eq (e.toEmbedding.trans f) rfl
  rw [eq,enum_place] at h
  have sq : q = enumerate b.provisional e.toEmbedding := e.eq_pullback
  rwa [sq]

/-- Only the proper parts need admission before the request induction. -/
def stage : Stage J := ⟨n,b.provisional,l,b.laws,b.labelled,b.proper⟩

def diagram : Diagram ℕ X := { T with data := place b.provisional f }

theorem agree : Agree T b.diagram (labels l f) (records b.stage f) I := by
  refine ⟨b.ideal,fun _ _ => rfl,fun _ _ => rfl,?_,
    fun z _ => ⟨z,rfl,rfl⟩,fun z _ => ⟨z,rfl,rfl⟩⟩
  intro j hj
  exact ⟨b.ready.closed,place_closed _ _ b.laws,(b.ready.pieces j).part,
    b.same (T.cell_sub hj) (.inl ⟨j,hj,Subset.refl _⟩)⟩

theorem layout : Layout b.stage f b.diagram I := by
  refine ⟨rfl,b.ideal,b.cover,b.unused,?_,?_,?_⟩
  · intro i hi
    exact ⟨((b.agree.common i hi).same.part _ (Subset.refl _)).mp (b.ready.pieces i).part,
      b.small i hi⟩
  · intro i hi
    have sm := T.root_sub_cell i
    have h := b.same (sm.trans (T.cell_sub hi)) (.inl ⟨i,hi,sm⟩)
    have src : Source T (labels l f) (T.pred i) (T.root i) := b.roots i hi
    exact ⟨(h.part _ (Subset.refl _)).mp (b.ready.roots i),
      src.transfer b.agree (b.ideal hi) h⟩
  · intro E a lt
    have sm : E.map f ⊂ T.carrier I := by
      refine ⟨mapped b.cover _,fun rev => ?_⟩
      rw [← b.cover] at rev
      have le := card_le_card rev
      simp only [card_map,card_univ,Fintype.card_fin] at le
      exact lt.not_ge (le.trans (card_map (s := E) (f := f)).le)
    have src := b.old _ a sm
    exact Source.transfer (show Source T (labels l f) I (E.map f) from src)
      b.agree (Subset.refl _) (b.same sm.1 src)

/-- The resulting layout can be fed directly to the §3 completion theorem. -/
theorem finish [Infinite X] (large : 1 < n) :
    ∃ Q, ∃ k : Keep b.stage Q, ∃ g : Fin Q.n ↪ X, ∃ U : Diagram ℕ X, ∃ H,
      ∃ c : Layout Q g U H, Built k ∧ Growth b.layout c k ∧ Admissible c.block ∧
        Labelled c.block Q.l ∧ (∀ i, c.block.grade (mask Q.l i) = b.layout.block.grade (mask l i)) ∧
        (last l = ∅ → last Q.l = ∅) :=
  FaceCompletion.finish b.layout large

end Pieces

end
end VCSimpler.FO.Unsigned.FaceBoundary
