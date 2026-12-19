module

public import VCSimpler.FO.UnsignedCopyOrdinal
public import VCSimpler.FO.UnsignedLabelLift

/-! # Prescribed copying from completed finite amalgamation -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels.Copy

open Finset UnsignedCode Union.Rounds
open scoped Classical

variable {X J : Type} [DecidableEq X] [LinearOrder J] {s : System X}
  {a d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)} {f : Fin a ↪ X}
  {m : X → Mark J} {S : Set J} {w : Fin d → Mark J} {i : UnsignedCode.Embedding A D}

private theorem finish {c : ℕ} {p q F : Data (Fin n)} {C : Data (Fin c)}
    {l : Fin n → Mark J} {f : Fin c ↪ Fin n} {g : Fin d ↪ Fin n}
    (hc : Admissible C) (hd : Admissible D)
    (ec : C = enumerate p f) (ed : D = enumerate q g)
    (h : Union.Joined p q (univ.map f) (univ.map g) l F) :
    ∃ k, ∃ (G : Data (Fin k)) (w : Fin k → Mark J) (r : Fin n ↪ Fin k),
      Admissible G ∧ Labelled G w ∧ (∀ x, w (r x) = l x) ∧
      G.grade (last w) = p.grade (last l ∩ univ.map f) ∧
      (∀ x ∈ last l, G.row (last w) (r x) = F.row (last l) x) ∧
      ∃ (u : UnsignedCode.Embedding C G) (v : UnsignedCode.Embedding D G),
        (∀ x, u x = r (f x)) ∧ ∀ y, v y = r (g y) := by
  subst C D
  obtain ⟨k,G,w,r,adm,lab,old,gr,row,_,uv⟩ := LabelLift.finishJoined hc hd h
  exact ⟨k,G,w,r,adm,lab,old,gr,row,uv⟩

private theorem joinBlocks {c : ℕ} {C : Data (Fin c)} {v : Fin c → Mark J}
    (hc : Admissible C) (hv : Labelled C v)
    (hd : Admissible D) (hw : Labelled D w)
    (j : UnsignedCode.Embedding A C) (i : UnsignedCode.Embedding A D)
    (same : ∀ x, v (j x) = w (i x)) (gt : D.grade (last w) < C.grade (last v))
    (r : Fin d → ℕ) (leg : Legal D.part D.grade D.cuts (last w)
      (fun t => (last w).filter fun x => t ≤ r x))
    (bound : ∀ x ∈ last w, r x ≤ C.grade (last v))
    (agree : ∀ x, w (i x) = none → r (i x) = C.row (last v) (j x))
    (constant : (∀ x ∈ last v, C.row (last v) x = C.grade (last v)) →
      ∀ x ∈ last w, r x = C.grade (last v)) :
    ∃ k, ∃ (F : Data (Fin k)) (z : Fin k → Mark J), Admissible F ∧ Labelled F z ∧
      ∃ (u : UnsignedCode.Embedding C F) (v' : UnsignedCode.Embedding D F),
        (∀ x, z (u x) = v x) ∧ (∀ x, z (v' x) = w x) ∧ (∀ x, v' (i x) = u (j x)) ∧
        F.grade (last z) = C.grade (last v) ∧ ∀ x ∈ last w, F.row (last z) (v' x) = r x := by
  obtain ⟨n,f,g,z,F,comm,over,hf,hg,raw,left,right⟩ :=
    Pushout.common hc.laws hd.laws hv hw j i (fun x => (same x).symm)
  obtain ⟨H,raw',lab,_,_⟩ := ordinary raw (raw.both left right)
  let u := Pushout.side C f hc.laws.whole
  let b := Pushout.side D g hd.laws.whole
  have ed : D = enumerate (Pushout.extend D g) g := b.eq_pullback
  have lv : z ∘ f = v := funext hf
  have lw : z ∘ g = w := funext hg
  have tc : last z ∩ univ.map f = (last v).map f := by rw [← Union.last_map,lv]
  have td : last z ∩ univ.map g = (last w).map g := by rw [← Union.last_map,lw]
  have gc : (Pushout.extend C f).grade (last z ∩ univ.map f) = C.grade (last v) := by
    rw [tc]; exact u.grade _
  have rc (x) : (Pushout.extend C f).row (last z ∩ univ.map f) (f x) = C.row (last v) x := by
    rw [tc]; exact u.row _ _
  have eq (x) : f (j x) = g (i x) := DFunLike.congr_fun comm x
  let s := Function.extend g r (fun _ => 0)
  have es (y) : s (g y) = r y := g.injective.extend_apply _ _ y
  have hi : (Pushout.extend D g).grade (last z ∩ univ.map g) <
      (Pushout.extend C f).grade (last z ∩ univ.map f) := by
    rw [gc,td]; exact (b.grade (last w)).trans_lt gt
  obtain ⟨G,joined,rightrow,_⟩ := raw'.prescribed_enum (s := s) lab hi
    (by rw [← ed,lw]; simp only [es]; exact leg)
    (by
      intro x hx
      rw [td] at hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      rw [es,gc]; exact bound y hy)
    (by
      intro x hx
      rw [over] at hx
      obtain ⟨blank,root⟩ := mem_inter.mp hx
      obtain ⟨y,_,rfl⟩ := mem_map.mp root
      change s (f (j y)) = (Pushout.extend C f).row (last z ∩ univ.map f) (f (j y))
      rw [rc,eq,es]
      apply agree
      rw [← hg,← eq]; exact mem_last.mp blank)
    (by
      intro all x hx
      rw [td] at hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      rw [es,gc]
      apply constant _ y hy
      intro t ht
      rw [← rc,← gc]
      apply all
      rw [tc]; exact mem_map.mpr ⟨t,ht,rfl⟩)
  obtain ⟨k,B,l,t,hB,hl,old,gr,row,U,V,ue,ve⟩ :=
    finish hc hd (f := f) (p := Pushout.extend C f) u.eq_pullback ed joined
  refine ⟨k,B,l,hB,hl,U,V,?_,?_,?_,gr.trans gc,?_⟩
  · intro x; rw [ue,old,hf]
  · intro y; rw [ve,old,hg]
  · intro x; rw [ve,ue,eq]
  · intro y hy
    have h : g y ∈ last z ∩ univ.map g := by rw [td]; exact mem_map.mpr ⟨y,hy,rfl⟩
    rw [ve,row _ (mem_inter.mp h).1,rightrow _ h,es]


open Reduct

private theorem last_push {I : Type} [LinearOrder I] (e : I ↪o J) (l : Fin d → Mark I) :
    last (push e ∘ l) = last l := by
  ext x
  rw [mem_last,mem_last,Function.comp_apply]
  rcases l x with _ | ⟨i,k⟩ <;> simp [push]

private theorem narrow (e : S ↪o J) (he : ∀ i, e i = i.val)
    (lab : Labelled D w) (below : Below S w) :
    Labelled D (project e ∘ w) ∧ push e ∘ (project e ∘ w) = w := by
  let b := project e ∘ w
  have eq : push e ∘ b = w := by
    funext x
    simp only [b,Function.comp_apply]
    rcases h : w x with _ | ⟨j,k⟩
    · rfl
    · let i : S := ⟨j,below x j k h⟩
      have hi : e i = j := he i
      rw [← hi,project_hit,push]
  refine ⟨?_,eq⟩
  rw [← eq] at lab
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

/-- Complete over the allowed alphabet so no extra round can occur beyond the cut. -/
theorem prescribed (J : Type) [LinearOrder J] : Prescribed J := by
  intro S _ a c d A C D v w hc hv bv hd hw bw j i same gt r leg bound agree constant
  let e : S ↪o J := OrderEmbedding.subtype (· ∈ S)
  obtain ⟨lv,ev⟩ := narrow e (fun _ => rfl) hv bv
  obtain ⟨lw,ew⟩ := narrow e (fun _ => rfl) hw bw
  have tv := last_push e (project e ∘ v)
  have tw := last_push e (project e ∘ w)
  rw [ev] at tv
  rw [ew] at tw
  obtain ⟨k,F,z,hF,hz,u,b,hu,hb,comm,gr,row⟩ := joinBlocks hc lv hd lw j i
    (fun x => congrArg (project e) (same x)) (by rwa [← tv,← tw]) r
    (by rwa [← tw]) (by rwa [← tv,← tw])
    (by
      rw [← tv]
      intro x hx
      apply agree
      exact (congrFun ew (i x)).symm.trans (by rw [Function.comp_apply,hx]; rfl))
    (by rwa [← tv,← tw])
  refine ⟨k,F,push e ∘ z,hF,push_legal e hz,?_,u,b,?_,?_,comm,?_,?_⟩
  · intro x j k h
    simp only [Function.comp_apply] at h
    revert h
    rcases z x with _ | ⟨t,d⟩ <;> intro h
    · contradiction
    · simp only [push,Option.some.injEq,Prod.mk.injEq] at h
      rw [← h.1]; exact t.property
  · intro x; rw [Function.comp_apply,hu]; exact congrFun ev x
  · intro x; rw [Function.comp_apply,hb]; exact congrFun ew x
  · rwa [last_push,tv]
  · rwa [last_push,tw]

/-- Both copying alternatives at any canonical cut, with no amalgamation hypothesis. -/
theorem copy_at_cut {ξ : Ordinal.{0}} {z : Fin d → Mark ξ.ToType}
    [Infinite X] [Countable X] (le : ξ ≤ s.height)
    (root : Realizes s (marks s ξ) A (z ∘ i) f) (adm : Admissible D) (lab : Labelled D z)
    (condition : Tie i z ∨ s.K (s.remaining ξ) = ⊤ ∧ Cap s (marks s ξ) i f z) :
    ∃ g : Fin d ↪ X, Realizes s (marks s ξ) D z g ∧ ∀ x, g (i x) = f x :=
  at_cut (prescribed _) le root adm lab condition

end VCSimpler.FO.Unsigned.System.LinearLabels.Copy
