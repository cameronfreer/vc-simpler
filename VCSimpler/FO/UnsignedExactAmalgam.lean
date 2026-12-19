module

public import VCSimpler.FO.UnsignedExactAmalgamSupport

/-! # Strong labelled amalgamation with exactly the original rounds (Lemma 3.12) -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.ExactAmalgam

open Finset UnsignedCode System.LinearLabels VCSimpler.FO.Unsigned.Union Union.Rounds
open scoped Classical

variable {J : Type} [LinearOrder J] {a c d n : ℕ}
  {A : Data (Fin a)} {C : Data (Fin c)} {D : Data (Fin d)} {F : Data (Fin n)}
  {v : Fin c → Mark J} {w : Fin d → Mark J} {z : Fin n → Mark J}

/-- The two images meet exactly in the root. Both marks and their absence
are preserved, and the set of occupied rounds is exactly the union. -/
structure Amalgam (i : Embedding A C) (j : Embedding A D)
    (v : Fin c → Mark J) (w : Fin d → Mark J)
    (z : Fin n → Mark J) (u : Embedding C F) (t : Embedding D F) : Prop where
  admitted : Admissible F
  labelled : Labelled F z
  left : ∀ x, z (u x) = v x
  right : ∀ y, z (t y) = w y
  comm : ∀ x, u (i x) = t (j x)
  overlap : ∀ x y, u x = t y → ∃ b, i b = x ∧ j b = y
  rounds : occupied z = occupied v ∪ occupied w

variable {i : Embedding A C} {j : Embedding A D} {f : Fin c ↪ Fin n} {g : Fin d ↪ Fin n}

/-- Complete the common carrier without losing either the overlap or
the final row chosen on its right side. -/
private theorem complete (hc : Admissible C) (hd : Admissible D)
    (comm : i.toEmbedding.trans f = j.toEmbedding.trans g)
    (over : univ.map f ∩ univ.map g = univ.map (i.toEmbedding.trans f))
    (hf : ∀ x, z (f x) = v x) (hg : ∀ y, z (g y) = w y)
    (cover : univ.map f ∪ univ.map g = univ)
    (laws : Laws F) (lab : Labelled F z)
    (left : SameOn (Pushout.extend C f) F (univ.map f))
    (right : SameOn (Pushout.extend D g) F (univ.map g))
    (parts : ∀ B, F.part B ↔ B = univ ∨
      (B ⊆ univ.map f ∧ (Pushout.extend C f).part B) ∨
      (B ⊆ univ.map g ∧ (Pushout.extend D g).part B)) :
    ∃ k, ∃ (G : Data (Fin k)) (l : Fin k → Mark J) (u : Embedding C G) (t : Embedding D G),
      Amalgam i j v w l u t ∧ G.grade (last l) = F.grade (last z) ∧
        ∀ y ∈ last w, G.row (last l) (t y) = F.row (last z) (g y) := by
  let s := Pushout.into (Pushout.side C f hc.laws.whole) left
  let b := Pushout.into (Pushout.side D g hd.laws.whole) right
  have inh : Completion.Inherited s b := by
    intro E hE lt
    rcases (parts E).mp hE with rfl | ⟨sub,_⟩ | ⟨sub,_⟩
    · simp at lt
    · exact .inl sub
    · exact .inr sub
  obtain ⟨k,G,l,adm,leg,supp,u,t,r,old,hu,ht,gr,row⟩ := finish hc hd laws lab s b inh
  change ∀ x, u x = r (f x) at hu
  change ∀ y, t y = r (g y) at ht
  have eq (x) : f (i x) = g (j x) := DFunLike.congr_fun comm x
  refine ⟨k,G,l,u,t,⟨adm,leg,?_,?_,?_,?_,?_⟩,gr,?_⟩
  · intro x; rw [hu,old,hf]
  · intro y; rw [ht,old,hg]
  · intro x; rw [hu,ht,eq]
  · intro x y h
    rw [hu,ht] at h
    have xy := r.injective h
    have mem : f x ∈ univ.map f ∩ univ.map g := mem_inter.mpr
      ⟨mem_map_of_mem f (mem_univ _),mem_map.mpr ⟨y,mem_univ _,xy.symm⟩⟩
    rw [over] at mem
    obtain ⟨a,_,ha⟩ := mem_map.mp mem
    exact ⟨a,f.injective ha,g.injective ((eq a).symm.trans (ha.trans xy))⟩
  · rw [supp]
    ext β
    constructor
    · rintro ⟨x,d,h⟩
      have mem : x ∈ univ.map f ∪ univ.map g := cover.symm ▸ mem_univ x
      rcases mem_union.mp mem with hit | hit
      · obtain ⟨a,_,rfl⟩ := mem_map.mp hit
        exact .inl ⟨a,d,(hf a).symm.trans h⟩
      · obtain ⟨a,_,rfl⟩ := mem_map.mp hit
        exact .inr ⟨a,d,(hg a).symm.trans h⟩
    · rintro (⟨x,d,h⟩ | ⟨y,d,h⟩)
      · exact ⟨f x,d,(hf x).trans h⟩
      · exact ⟨g y,d,(hg y).trans h⟩
  · intro y hy
    rw [ht]
    exact row _ (by simpa [last,hg] using hy)

/-- Free final grade. The ordinary construction even gives its exact value. -/
theorem free (hc : Admissible C) (hv : Labelled C v) (hd : Admissible D) (hw : Labelled D w)
    (i : Embedding A C) (j : Embedding A D) (same : ∀ x, v (i x) = w (j x)) :
    ∃ k, ∃ (G : Data (Fin k)) (l : Fin k → Mark J) (u : Embedding C G) (t : Embedding D G),
      Amalgam i j v w l u t ∧ G.grade (last l) =
        joint (A.grade (last (v ∘ i.toEmbedding))) (C.grade (last v)) (D.grade (last w)) := by
  obtain ⟨n,f,g,z,F,comm,over,hf,hg,raw,left,right⟩ :=
    Pushout.common hc.laws hd.laws hv hw i j (fun x => (same x).symm)
  obtain ⟨H,h,lab,_,_⟩ := ordinary raw (raw.both left right)
  obtain ⟨k,G,l,u,t,joined,gr,_⟩ :=
    complete hc hd comm over hf hg h.cover h.laws lab h.left h.right h.parts
  refine ⟨k,G,l,u,t,joined,gr.trans ?_⟩
  have root : z ∘ (i.toEmbedding.trans f) = v ∘ i.toEmbedding := funext fun _ => hf _
  rw [h.formula,over]
  congr 1
  · rw [← root]
    exact Pushout.gradeLast (i.trans (Pushout.side C f hc.laws.whole))
  · rw [← show z ∘ f = v from funext hf]
    exact Pushout.gradeLast (Pushout.side C f hc.laws.whole)
  · rw [← show z ∘ g = w from funext hg]
    exact Pushout.gradeLast (Pushout.side D g hd.laws.whole)

/-- Case (a). The right final grade is already attained on the root. -/
theorem case_a (hc : Admissible C) (hv : Labelled C v) (hd : Admissible D) (hw : Labelled D w)
    (i : Embedding A C) (j : Embedding A D) (same : ∀ x, v (i x) = w (j x))
    (tie : D.grade (last w) = A.grade (last (v ∘ i.toEmbedding))) :
    ∃ k, ∃ (G : Data (Fin k)) (l : Fin k → Mark J) (u : Embedding C G) (t : Embedding D G),
      Amalgam i j v w l u t ∧ G.grade (last l) = C.grade (last v) := by
  obtain ⟨k,G,l,u,t,joined,gr⟩ := free hc hv hd hw i j same
  have le := hc.laws.mono (last v) _ i.image_part
  rw [Pushout.gradeLast i] at le
  exact ⟨k,G,l,u,t,joined,gr.trans ((joint_left le tie.ge).mpr tie)⟩

/-- Case (b). The prescribed entries are read on the entire unlabelled
right remainder, including points outside the root. -/
theorem case_b
    (hc : Admissible C) (hv : Labelled C v)
    (hd : Admissible D) (hw : Labelled D w)
    (i : Embedding A C) (j : Embedding A D)
    (same : ∀ x, v (i x) = w (j x)) (gt : D.grade (last w) < C.grade (last v))
    (r : Fin d → ℕ) (leg : Legal D.part D.grade D.cuts (last w)
      (fun t => (last w).filter fun x => t ≤ r x))
    (bound : ∀ x ∈ last w, r x ≤ C.grade (last v))
    (agree : ∀ x, w (j x) = none → r (j x) = C.row (last v) (i x))
    (constant : (∀ x ∈ last v, C.row (last v) x = C.grade (last v)) →
      ∀ x ∈ last w, r x = C.grade (last v)) :
    ∃ k, ∃ (G : Data (Fin k)) (l : Fin k → Mark J) (u : Embedding C G) (t : Embedding D G),
      Amalgam i j v w l u t ∧ G.grade (last l) = C.grade (last v) ∧
        ∀ y ∈ last w, G.row (last l) (t y) = r y := by
  obtain ⟨n,f,g,z,F,comm,over,hf,hg,raw,left,right⟩ :=
    Pushout.common hc.laws hd.laws hv hw i j (fun x => (same x).symm)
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
  have eq (x) : f (i x) = g (j x) := DFunLike.congr_fun comm x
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
      change s (f (i y)) = (Pushout.extend C f).row (last z ∩ univ.map f) (f (i y))
      rw [rc,eq,es]
      apply agree
      rw [← hg,← eq]; exact (mem_filter.mp blank).2)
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
  obtain ⟨k,B,l,U,V,am,gr,row⟩ :=
    complete hc hd comm over hf hg raw.cover joined.laws joined.labelled
      joined.left joined.right joined.parts
  refine ⟨k,B,l,U,V,am,gr.trans (joined.grade.trans gc),?_⟩
  intro y hy
  have h : g y ∈ last z ∩ univ.map g := by rw [td]; exact mem_map.mpr ⟨y,hy,rfl⟩
  rw [row y hy,rightrow _ h,es]

/-- In either grade-preserving case, the final row on the left is unchanged. -/
theorem Amalgam.left_row {u : Embedding C F} {t : Embedding D F}
    (h : Amalgam i j v w z u t) (gr : F.grade (last z) = C.grade (last v))
    (x) (hx : x ∈ last v) : F.row (last z) (u x) = C.row (last v) x := by
  have eq : last z ∩ univ.map u.toEmbedding = (last v).map u.toEmbedding := by
    rw [← last_map,show z ∘ u.toEmbedding = v from funext h.left]
  have tie : F.grade (last z ∩ univ.map u.toEmbedding) = F.grade (last z) := by
    rw [eq,u.grade,gr]
  have hit : u x ∈ last z ∩ univ.map u.toEmbedding := by
    rw [eq]; exact mem_map_of_mem _ hx
  rw [h.admitted.laws.agree _ _ u.image_part tie _ hit,eq]
  exact u.row _ _

end VCSimpler.FO.Unsigned.ExactAmalgam
