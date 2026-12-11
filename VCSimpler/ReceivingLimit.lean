module

public import VCSimpler.Descent
public import VCSimpler.LimitStamps
public import VCSimpler.Reading

/-! # Reception survives countable limits on the fixed coded domain -/

@[expose] public section

namespace VCSimpler.Reading

open Coding

variable {M : Type*} [chartLanguage.Structure M] {δ : Ordinal.{0}}

theorem receiver_limit (hd : Order.IsSuccLimit δ) (tower : Set.Iio δ → M → Stamp)
    (recv : ∀ i : Set.Iio δ, Receiver i (tower i))
    (proj : ∀ i j : Set.Iio δ, i ≤ j → ∀ x, (tower j x).project i = tower i x) :
    ∃! l : M → Stamp, Receiver δ l ∧ ∀ (i : Set.Iio δ) x, (l x).project i = tower i x := by
  classical
  let l (x : M) := Stamp.atLimit (fun j => tower j x)
  have hp (i : Set.Iio δ) (x : M) : (l x).project i = tower i x :=
    Stamp.atLimit_project _ (fun a b h => proj a b h x) i
  have vis (x : M) : (l x).project δ = l x := Stamp.atLimit_visible _ (fun a b h => proj a b h x)
  let i₀ : Set.Iio δ := ⟨0,bot_lt_iff_ne_bot.mpr hd.ne_bot⟩
  have law : Lawful δ l := by
    refine ⟨(recv i₀).1.infinite,(recv i₀).1.covers,vis,?_⟩
    intro n d xs names β hb
    let j : Set.Iio δ := ⟨Order.succ β,hd.succ_lt hb⟩
    have hβ : β < j.val := Order.lt_succ β
    have eq : startingMask (tower j ∘ xs) β = startingMask (l ∘ xs) β := by
      ext x
      simp only [mem_startingMask,Function.comp_apply, ← hp,Stamp.present_project hβ]
    simpa only [eq,← hp,Stamp.offset_project hβ] using (recv j).1.blocks d xs names β hβ
  refine ⟨l,⟨⟨law,?_⟩,hp⟩,?_⟩
  · intro n a k D fits minimal xs names root
    obtain ⟨i,early⟩ := Stamp.finite_visible hd D.label D.visible
    let E := D.project i i.property.le
    have same : E.label = D.label := funext early
    have emin : E.tables.MinimalOver (finalTop E.label) (Finset.univ.image (Fin.castAdd k)) := same ▸ minimal
    obtain ⟨ys,copy,atStage⟩ := (recv i).2 n a k E fits emin xs names
      (fun x => by rw [← hp,root]; rfl)
    let tuple := Fin.append xs ys
    let U : Chart (Fin (n+k)) δ := {
      tables := D.tables, legal := D.legal, label := l ∘ tuple, visible := fun x => vis _
      blocks := fun β hb => law.blocks D.base tuple copy β hb }
    have eq (x) : (U.label x).project i = D.label x :=
      (hp i (tuple x)).trans ((atStage x).trans (congrFun same x))
    have matchTop : startingMask U.label i = finalTop D.label := by
      rw [← U.top_after_projection i.property.le]
      exact congrArg finalTop (funext eq)
    have shrink : D.tables.Thin (finalTop U.label) (finalTop D.label) := matchTop ▸ U.final_thin_start i.property.le
    have onRoot (x : Fin n) : U.label (Fin.castAdd k x) = D.label (Fin.castAdd k x) := by
      change l (Fin.append xs ys (Fin.castAdd k x)) = _
      simpa using root x
    have trace : finalTop U.label ∩ Finset.univ.image (Fin.castAdd k) =
        finalTop D.label ∩ Finset.univ.image (Fin.castAdd k) := by
      ext x
      simp only [Finset.mem_inter,mem_finalTop,and_congr_left_iff]
      intro hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
      rw [onRoot]
    have ht := minimal _ shrink trace
    refine ⟨ys,copy,fun x => ?_⟩
    change U.label x = D.label x
    cases he : D.label x with
    | none => exact mem_finalTop.mp (ht.symm ▸ mem_finalTop.mpr he)
    | some v => exact Stamp.eq_of_project_some ((eq x).trans he)
  · rintro l' ⟨hr,proj'⟩
    funext x
    obtain ⟨i,hi⟩ := Stamp.finite_visible hd (fun b : Bool => if b then l' x else l x)
      (fun b => by cases b <;> simp [hr.1.visible,vis])
    have left : (l' x).project i = l' x := by simpa using hi true
    have right : (l x).project i = l x := by simpa using hi false
    exact left.symm.trans ((proj' i x).trans ((hp i x).symm.trans right))

end VCSimpler.Reading
