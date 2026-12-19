module

public import VCSimpler.FO.FaceUnionNext
public import VCSimpler.FO.FaceUnionStore

/-! # The old faces remain closed subblocks of a completed union -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J] {n m : ℕ}

open Completion FaceCompletion
namespace Pasting
variable {ι : Type} {S : Finset ι} {F : ι → Patch X J} (a : Pasting S F)
    (d : Cover a.T a.I a.f (a.mark ∘ a.f))
    {Q : Stage J} {k : Keep d.pieces.stage Q} {g : Fin Q.n ↪ X}
    {U H} {c : Layout Q g U H} (grow : Growth d.layout c k)
    (adm : Admissible c.block) (code : ℕ → X) (inj : Set.InjOn code ↑H)
    (mark : X → Mark J) (eq : mark ∘ g = Q.l)

include grow in
theorem grown_same {B : Finset X} (part : a.T.data.part B) (sm : B ⊂ a.T.carrier a.I) :
    Union.SameOn a.T.data (place c.block g) B := by
  have sub : B ⊆ univ.map a.f := by rw [d.points]; exact sm.1
  have lt : B.card < a.n := by
    have h := card_lt_card sm
    rwa [← d.points,card_map,card_univ,Fintype.card_fin] at h
  have first := d.pieces.same sm.1 (d.pieces.old B part sm)
  have mid : Union.SameOn (place d.pieces.provisional a.f) U.data B := by
    rw [c.data]
    exact place_keep grow.points sub lt
  have both := first.trans mid
  exact both.trans (stored_same c ((both.part _ (Subset.refl _)).mp part) (lt.trans_le k.le))

include grow in
theorem grown_sub (keep : ∀ i ∈ a.I, code i = a.code i)
    {t} (ht : t ∈ S) (sm : (F t).pts ⊂ a.T.carrier a.I) :
    (F t).Sub (storePatch c adm code inj mark eq) := by
  have ins := a.inside t ht
  have part := (ins.same.part _ (Subset.refl _)).mp (F t).whole
  have same := ins.same.trans (a.grown_same d grow part sm)
  have sub : (F t).pts ⊆ univ.map a.f := by rw [d.points]; exact sm.1
  have hit (u) (hu : u ∈ (F t).I) : a.e t u ∈ a.I := by
    rw [a.used]
    exact mem_biUnion.mpr ⟨t,ht,mem_map_of_mem _ hu⟩
  refine ⟨?_,(same.part _ (Subset.refl _)).mp (F t).whole,same,?_,?_⟩
  · change (F t).pts ⊆ U.carrier H
    rw [← c.cover]
    refine sub.trans ?_
    have comm : k.f.trans g = a.f := grow.points
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨k.f i,mem_univ _,DFunLike.congr_fun comm i⟩
  · intro x hx
    refine (a.marks t ht x hx).trans ?_
    change a.mark x = mark x
    obtain ⟨i,_,rfl⟩ := mem_map.mp (sub hx)
    have comm : g (k.f i) = a.f i := DFunLike.congr_fun grow.points i
    exact (k.lab i).symm.trans ((congrFun eq (k.f i)).symm.trans (congrArg mark comm))
  intro u hu
  have old := hit _ hu
  refine ⟨a.e t u,grow.sub old,((keep _ old).trans (a.codes t ht _ hu)).symm,
    (ins.cell _ hu).trans (grow.cells _ old),?_⟩
  change ((F t).T.pred u).image (F t).code = (U.pred (a.e t u)).image code
  have pe : a.T.pred (a.e t u) = U.pred (a.e t u) := grow.pred _ old
  rw [← pe,← ins.pred _ hu,map_eq_image,image_image]
  exact image_congr (fun v hv => ((keep _ (hit _ ((F t).ideal hu hv))).trans
    (a.codes t ht _ ((F t).ideal hu hv))).symm)

end Pasting
end
end VCSimpler.FO.Unsigned.FaceBoundary
