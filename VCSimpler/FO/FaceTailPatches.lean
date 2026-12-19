module

public import VCSimpler.FO.FaceUnionExistence

/-! # Faces whose label rounds come from their generators

A completed boundary adds points but no occupied rounds. Tracing a label
back to a strict subface therefore supplies a generator of the same round.
-/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds
open Completion FaceCompletion
open scoped Classical

variable {G J : Type} [DecidableEq G] [LinearOrder J] {round : G → J} {s : Finset G}
  {F : Finset G → Patch (Finset G × ℕ) J}

private def FaceRounds (round : G → J) (s : Finset G) (p : Patch (Finset G × ℕ) J) : Prop :=
  ∀ x i t, x ∈ p.pts → p.mark x = some (i,t) → ∃ z ∈ s, round z = i

private theorem small_rounds {p : Patch (Finset G × ℕ) J} (ok : Good round s p)
    (small : s.card ≤ 1) : FaceRounds round s p := by
  intro x i t hx hmark
  have size : p.pts.card = faceSize s.card := by
    rw [Patch.pts,← p.points,card_map,card_univ,Fintype.card_fin,ok.size]
  have pos : faceSize 0 < faceSize s.card := (card_pos.mpr ⟨x,hx⟩).trans_eq size
  obtain ⟨z,hz⟩ := card_pos.mp (faceSize_mono.lt_iff_lt.mp pos)
  have le : p.pts.card ≤ 1 := size.trans_le (faceSize_mono.monotone small)
  have eq := card_le_one.mp le x hx (seed z) (ok.seed_mem hz)
  rw [eq,(ok.seeds z hz).1] at hmark
  exact ⟨z,hz,congrArg Prod.fst (Option.some.inj hmark)⟩

/-- Keep the construction history until every output round has been
traced back through the pasted enumeration to a proper face. -/
private theorem grow_boundary_rounds (good : ∀ t ⊂ s, Good round t (F t))
    (rounds : ∀ t ⊂ s, FaceRounds round t (F t)) (large : 1 < s.card)
    (a : Pasting s.ssubsets F) :
    ∃ p, Next s F p ∧ Older s p F ∧ FaceRounds round s p := by
  have d := proper_cover good large a
  have pad (t) (ht : t ⊂ s) : (F t).pts.card = faceSize t.card := by
    change ((F t).T.carrier (F t).I).card = _
    rw [← (F t).points,card_map,card_univ,Fintype.card_fin,(good t ht).size]
  obtain ⟨Q,k,g,U,H,c,size,hist,grow,adm,_,_,dep,fresh⟩ :=
    d.finish_fresh (proper_large good large a) large (fun u => (F u).pts) pad a.carrier
      (a.old_points good)
  obtain ⟨code,inj,keep,tags⟩ := a.extend_code (H := H) good
  let mark := Function.extend g Q.l (fun _ => none)
  have lab : mark ∘ g = Q.l := funext fun i => g.injective.extend_apply Q.l (fun _ => none) i
  let p := storePatch c adm code inj mark lab
  have hit : p.pts = univ.map g := c.cover.symm
  have old := growth_older a d grow hist (p := p) hit
    (storePatch_enumerate c adm code inj mark lab) (a.old_points good) fresh
  have present : FaceRounds round s p := by
    intro x i t hx hmark
    rw [hit] at hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    have hy : Q.l y = some (i,t) := (congrFun lab y).symm.trans hmark
    obtain ⟨j,b,hj⟩ := hist.rounds y i t hy
    have m : a.f j ∈ s.ssubsets.biUnion (fun u => (F u).pts) := by
      rw [← a.points]
      exact mem_map_of_mem _ (mem_univ j)
    obtain ⟨u,hu,mem⟩ := mem_biUnion.mp m
    have lt := mem_ssubsets.mp hu
    obtain ⟨z,hz,eq⟩ := rounds u lt (a.f j) i b mem ((a.marks u hu _ mem).trans hj)
    exact ⟨z,lt.1 hz,eq⟩
  refine ⟨p,⟨size,?_,?_,?_,tags⟩,old,present⟩
  · intro x hx
    rw [hit] at hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    intro h
    have mem : i ∈ last Q.l :=
      mem_filter.mpr ⟨mem_univ _,(congrFun lab i).symm.trans h⟩
    rw [dep (a.no_last good)] at mem
    exact notMem_empty _ mem
  · intro t ht
    have h := mem_ssubsets.mpr ht
    exact a.grown_sub d grow adm code inj mark lab keep h (by
      rw [a.carrier]; exact proper_strict good large t h)
  intro x hx
  rw [hit] at hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  by_cases hi : i ∈ univ.map k.f
  · obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    left
    rw [← a.points]
    exact mem_map.mpr ⟨j,mem_univ _,(DFunLike.congr_fun grow.points j).symm⟩
  exact .inr (fresh _ hi)

private theorem extend_rounds
    (ih : ∀ t ⊂ s, Good round t (F t) ∧ FaceRounds round t (F t))
    (sub : ∀ u ⊂ s, ∀ t ⊆ u, Below t (F t) (F u)) :
    ∃ p, (Good round s p ∧ FaceRounds round s p) ∧
      (∀ t ⊂ s, Below t (F t) p) ∧ Older s p F := by
  have good := fun t ht => (ih t ht).1
  rcases le_or_gt s.card 1 with small | large
  · obtain ⟨p,ok,below,tr⟩ := small_step good sub small
    exact ⟨p,⟨ok,small_rounds ok small⟩,below,tr⟩
  obtain ⟨a⟩ := paste_proper good sub
  obtain ⟨p,h,tr,present⟩ := grow_boundary_rounds good (fun t ht => (ih t ht).2) large a
  obtain ⟨ok,below⟩ := h.inherit_all good sub large
  exact ⟨p,⟨ok,present⟩,below,tr⟩

/-- Coherent patches with the proper-part trace property in which every
occupied round of every face is the round of one of its generators. -/
theorem patches_rounds (round : G → J) :
    ∃ F : Finset G → Patch (Finset G × ℕ) J, (∀ s, Good round s (F s)) ∧
      (∀ s t, s ⊆ t → Below s (F s) (F t)) ∧ (∀ s, Older s (F s) F) ∧
      ∀ s x i t, x ∈ (F s).pts → (F s).mark x = some (i,t) → ∃ z ∈ s, round z = i := by
  let _ : Nonempty (Patch (Finset G × ℕ) J) := ⟨emptyPatch _ _⟩
  have congr : ∀ (s : Finset G) (p : Patch (Finset G × ℕ) J) (A B : Finset G → _),
      (∀ t ⊂ s, A t = B t) → (Older s p A ↔ Older s p B) := by
    intro s p A B eq
    unfold Older
    refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => exists_congr fun t => ?_
    exact and_congr_right fun h => by rw [eq t h]
  obtain ⟨F,ok,sub,tr⟩ := face_recursion_extra
    (fun s p => Good round s p ∧ FaceRounds round s p)
    (fun s p _ q => Below s p q) Older congr (fun _ _ ih inc => extend_rounds ih inc)
    (fun _ p _ => ⟨Patch.Sub.refl p,fun _ h _ => h,fun _ h _ => h⟩)
  exact ⟨F,fun s => (ok s).1,sub,tr,fun s => (ok s).2⟩

end VCSimpler.FO.Unsigned.FaceBoundary
