module

public import VCSimpler.FO.UnsignedLabelLift
public import VCSimpler.FO.UnsignedReduct

/-! # Restricting completion to the occupied rounds of a finite block -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.ExactAmalgam

open Finset UnsignedCode System.LinearLabels System.LinearLabels.Reduct Union.Rounds
open scoped Classical

variable {J : Type} [LinearOrder J] {a c d n : ℕ} {A : Data (Fin a)}
  {C : Data (Fin c)} {D : Data (Fin d)} {F : Data (Fin n)} {z : Fin n → Mark J}

/-- Only round indices matter here. New departure times within a round are allowed. -/
def occupied (z : Fin n → Mark J) : Set J := {j | ∃ x d, z x = some (j,d)}

omit [LinearOrder J] in
theorem occupied_finite (z : Fin n → Mark J) : (occupied z).Finite := by
  let f (x : Fin n) := (z x).map Prod.fst
  have inj : Function.Injective (some : J → Option J) := fun _ _ h => Option.some.inj h
  apply Set.Finite.subset ((Set.finite_range f).preimage inj.injOn)
  rintro j ⟨x,d,h⟩
  exact ⟨x,by simp [f,h]⟩

private theorem restrict (lab : Labelled F z) :
    ∃ b : Fin n → Mark (occupied z), Labelled F b ∧
      push (OrderEmbedding.subtype (· ∈ occupied z)) ∘ b = z ∧ last b = last z := by
  let e : occupied z ↪o J := OrderEmbedding.subtype (· ∈ occupied z)
  let b := project e ∘ z
  have eq : push e ∘ b = z := by
    funext x
    simp only [b,Function.comp_apply]
    rcases h : z x with _ | ⟨j,d⟩
    · rfl
    · let i : occupied z := ⟨j,x,d,h⟩
      exact congrArg (push e) (project_hit e i d)
  refine ⟨b,?_,eq,?_⟩
  · rw [← eq] at lab
    intro i
    have st : start (push e ∘ b) (e i) = start b i := by
      ext x
      change present (e i) (push e (b x)) ↔ present i (b x)
      rcases b x with _ | ⟨j,k⟩ <;> simp [push,present]
    have tm : (fun x => time (e i) ((push e ∘ b) x)) = fun x => time i (b x) := by
      funext x
      simp only [Function.comp_apply]
      rcases b x with _ | ⟨j,k⟩ <;> simp [push,time]
    specialize lab (e i)
    rw [st,tm] at lab
    exact lab
  · ext x
    have h := congrFun eq x
    simp only [last,mem_filter,mem_univ,true_and,← h,Function.comp_apply]
    rcases b x with _ | ⟨j,k⟩ <;> simp [push]

private theorem restore {k : ℕ} {b : Fin n → Mark (occupied z)}
    {w : Fin k → Mark (occupied z)} (r : Fin n ↪ Fin k)
    (eq : push (OrderEmbedding.subtype (· ∈ occupied z)) ∘ b = z)
    (old : ∀ x, w (r x) = b x) :
    let l := push (OrderEmbedding.subtype (· ∈ occupied z)) ∘ w
    (∀ x, l (r x) = z x) ∧ occupied l = occupied z ∧ last l = last w := by
  intro l
  have hl (x) : l (r x) = z x := by
    unfold l
    rw [Function.comp_apply,old]
    exact congrFun eq x
  refine ⟨hl,Set.Subset.antisymm ?_ ?_,?_⟩
  · rintro i ⟨x,d,h⟩
    simp only [l,Function.comp_apply] at h
    revert h
    rcases w x with _ | ⟨j,t⟩
    · intro h; contradiction
    · intro h
      change some (j.val,t) = some (i,d) at h
      have hi : j.val = i := congrArg Prod.fst (Option.some.inj h)
      rw [← hi]; exact j.property
  · rintro i ⟨x,d,h⟩
    exact ⟨r x,d,(hl x).trans h⟩
  · ext x
    simp only [last,mem_filter,mem_univ,true_and,l,Function.comp_apply]
    rcases w x with _ | ⟨j,t⟩ <;> simp [push]

/-- Equal-grade label lifting introduces no new rounds, even in a sparse order. -/
theorem extend {u : Fin a → Mark J} (h : Laws F) (hu : Labelled A u)
    (j : Embedding A F) (eq : F.grade univ = A.grade univ) :
    ∃ w, Labelled F w ∧ (∀ x, w (j x) = u x) ∧ occupied w = occupied u ∧
      F.grade (last w) = A.grade (last u) := by
  obtain ⟨b,lab,hb,lb⟩ := restrict hu
  obtain ⟨w,hw,old,gr⟩ := LabelLift.extend h lab j eq
  obtain ⟨agree,supp,lastEq⟩ := restore j.toEmbedding hb old
  exact ⟨_,push_legal _ hw,agree,supp,by rw [lastEq,gr,lb]⟩

/-- Complete in the order of occupied rounds, then return to the original order.
The embedding of the raw carrier keeps the two sides disjoint off their root. -/
theorem finish (hc : Admissible C) (hd : Admissible D)
    (h : Laws F) (lab : Labelled F z) (f : Embedding C F) (g : Embedding D F)
    (sides : Completion.Inherited f g) :
    ∃ k, ∃ (G : Data (Fin k)) (w : Fin k → Mark J), Admissible G ∧ Labelled G w ∧
      occupied w = occupied z ∧
      ∃ (u : Embedding C G) (v : Embedding D G) (r : Fin n ↪ Fin k),
        (∀ x, w (r x) = z x) ∧ (∀ x, u x = r (f x)) ∧ (∀ y, v y = r (g y)) ∧
        G.grade (last w) = F.grade (last z) ∧
        ∀ x ∈ last z, G.row (last w) (r x) = F.row (last z) x := by
  obtain ⟨b,lb,eq,final⟩ := restrict lab
  obtain ⟨k,G,w,adm,hw,u,v,r,old,hu,hv,gr,row⟩ :=
    Completion.finish (Completion.attach (Pushout.rawUnion _) (LabelLift.liftLabels _))
      hc hd h lb f g sides
  obtain ⟨agree,supp,lastEq⟩ := restore r eq old
  refine ⟨k,G,_,adm,push_legal _ hw,supp,u,v,r,agree,hu,hv,?_,?_⟩
  · rw [lastEq,gr,final]
  · rw [lastEq,← final]
    exact row

end VCSimpler.FO.Unsigned.ExactAmalgam
