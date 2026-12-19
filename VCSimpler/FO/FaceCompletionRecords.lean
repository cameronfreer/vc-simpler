module

public import VCSimpler.FO.FaceCompletionPlace

/-! # Round records on an embedded finite carrier
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceCompletion
open Finset UnsignedCode System.LinearLabels Union.Rounds Completion
open scoped Classical
noncomputable section

variable {J : Type} [LinearOrder J] {a c d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
  {P Q R : Stage J}

open SupportGrade SupportRow
variable {X : Type} [DecidableEq X] {I H : Finset ℕ} {j : ℕ} {B C : Finset X}
  {f : Fin P.n ↪ X} {g : Fin Q.n ↪ X}


theorem seq_map (l : Fin n → Mark J) (e : Fin c ↪ Fin n) (i : J) (t : ℕ) :
    (seq (l ∘ e) i t).map e = seq l i t ∩ univ.map e := by
  rw [seq_inter,← mask_inter,← mask_map]
  unfold seq cut Tables.threshold
  rw [filter_map]; rfl

def records (P : Stage J) (f : Fin P.n ↪ X) : Records X J where
  mask i := (mask P.l i).map f
  cut i t := (seq P.l i t).map f
  unique := by
    intro C i j e a b
    let U := univ.filter fun x => f x ∈ C
    have hit (B : Finset (Fin P.n)) : B.map f ∩ C = (B ∩ U).map f := by
      ext x
      simp only [mem_inter,mem_map,U,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨⟨y,h,rfl⟩,hc⟩; exact ⟨y,⟨h,hc⟩,rfl⟩
      · rintro ⟨y,⟨h,hc⟩,rfl⟩; exact ⟨⟨y,h,rfl⟩,hc⟩
    simp only [hit] at e a b
    exact (rounds P.l).unique (C := U) (map_injective f e)
      (a.imp fun t h => fun eq => h (congrArg (Finset.map f) eq))
      (b.imp fun t h => fun eq => h (congrArg (Finset.map f) eq))

theorem records_keep {k : Keep P Q} (comm : k.f.trans g = f) :
    Copies (records P f) (records Q g) (univ.map f) ∧
    Copies (records Q g) (records P f) (univ.map f) := by
  have lab : Q.l ∘ k.f = P.l := funext k.lab
  have m (i) : (records P f).mask i ∩ univ.map f = (records Q g).mask i ∩ univ.map f := by
    change (mask P.l i).map f ∩ univ.map f = (mask Q.l i).map g ∩ univ.map f
    rw [inter_eq_left.mpr (map_subset_map.mpr (subset_univ _)),← comm,← map_map,← map_map,
      ← map_inter,← mask_map,lab]
  have c (i) : restrictTo (univ.map f) ((records P f).cut i) =
      restrictTo (univ.map f) ((records Q g).cut i) := by
    funext t
    change (seq P.l i t).map f ∩ univ.map f = (seq Q.l i t).map g ∩ univ.map f
    rw [inter_eq_left.mpr (map_subset_map.mpr (subset_univ _)),← comm,← map_map,← map_map,
      ← map_inter,← seq_map,lab]
  exact ⟨fun i _ => ⟨i,m i,c i⟩,fun i _ => ⟨i,(m i).symm,(c i).symm⟩⟩

theorem records_legal (P : Stage J) (f : Fin P.n ↪ X) (i : J)
    (part : (place P.p f).part C) :
    let p := place P.p f
    Legal p.part p.grade p.cuts ((records P f).mask i ∩ C)
      (restrictTo C ((records P f).cut i)) := by
  obtain ⟨U,u,rfl⟩ := part
  have leg : Legal P.p.part P.p.grade P.p.cuts (mask P.l i ∩ U)
      (fun t => seq P.l i t ∩ U) := by
    simp only [mask_inter,seq_inter]
    exact P.lab i U u
  have w := place_legal _ f leg
  simp only [map_inter] at w
  exact w

theorem records_face {T : Diagram ℕ X}
    (h : T.Ready) (l : (records P f).OnCells T) (hi : T.Retained I)
    (roots : Roots T (records P f) I) (eq : univ.map f = T.carrier I) :
    Labelled (face h l hi roots f eq) P.l := by
  apply of_whole (face_laws h l hi roots eq)
  intro i
  apply face_legal
  have w := (valid_plan h l hi.ideal roots).records h.coherent hi.ideal l i
  have sub (U : Finset (Fin P.n)) : U.map f ⊆ T.carrier I := mapped eq _
  rw [restrict_self (r := (records P f).cut i) (fun t => sub (seq P.l i t)),
    inter_eq_left.mpr (show (records P f).mask i ⊆ T.carrier I from sub (mask P.l i))] at w
  exact w

end
end VCSimpler.FO.Unsigned.FaceCompletion
