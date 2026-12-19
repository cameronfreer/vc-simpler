module

public import VCSimpler.FO.EqualTerminalUnion
public import VCSimpler.FO.UnsignedExactAmalgam

/-! # Strong labelled amalgamation at equal terminal grade

The criterion is agreement of the two final rows on the permanent
root points, and agreement on whether there is a low entry.
Completion is performed over the occupied rounds of the raw union.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.EqualTerminal

open Finset UnsignedCode System.LinearLabels VCSimpler.FO.Unsigned.Union Union.Rounds
open ExactAmalgam
open scoped Classical

variable {J : Type} [LinearOrder J] {a c d n : ℕ}
  {A : Data (Fin a)} {C : Data (Fin c)} {D : Data (Fin d)} {F : Data (Fin n)}
  {v : Fin c → Mark J} {w : Fin d → Mark J} {z : Fin n → Mark J}
  {i : Embedding A C} {j : Embedding A D} {f : Fin c ↪ Fin n} {g : Fin d ↪ Fin n}

theorem low_map (e : Embedding C F) (B : Finset (Fin c)) :
    Low F (B.map e.toEmbedding) ↔ Low C B := by
  unfold Low
  rw [e.grade]
  constructor
  · rintro ⟨x,hx,lt⟩
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact ⟨y,hy,by rwa [e.row] at lt⟩
  · rintro ⟨y,hy,lt⟩
    exact ⟨e y,mem_map_of_mem _ hy,by rwa [e.row]⟩

/-- A closed trace attaining the full grade sees a low entry exactly
when the ambient row has one. -/
theorem low_trace_iff (h : Laws F) {B E : Finset (Fin n)} (part : F.part E)
    (tie : F.grade (B ∩ E) = F.grade B) : Low F (B ∩ E) ↔ Low F B := by
  constructor
  · rintro ⟨x,hx,lt⟩
    exact ⟨x,(mem_inter.mp hx).1,by rw [h.agree _ _ part tie _ hx,← tie]; exact lt⟩
  · intro low
    by_contra no
    have fix : F.cuts B (F.grade B) ∩ E = B ∩ E := by
      apply Finset.Subset.antisymm (inter_subset_inter_right (filter_subset _ _))
      intro x hx
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hx).1,?_⟩,(mem_inter.mp hx).2⟩
      rw [h.agree _ _ part tie _ hx,← tie]
      exact le_of_not_gt fun lt => no ⟨x,hx,lt⟩
    have full := (h.whole_legal B).start.rigid part h.whole (subset_univ _) (subset_univ _) tie fix
    exact (cuts_full_iff _ _).mp full low

omit [LinearOrder J] in
theorem low_embedding_iff (h : Laws F) (e : Embedding C F)
    (labels : ∀ x, z (e x) = v x) (gr : F.grade (last z) = C.grade (last v)) :
    Low C (last v) ↔ Low F (last z) := by
  have tr : last z ∩ univ.map e.toEmbedding = (last v).map e.toEmbedding := by
    rw [← last_map,show z ∘ e.toEmbedding = v from funext labels]
  have tie : F.grade (last z ∩ univ.map e.toEmbedding) = F.grade (last z) := by
    rw [tr,e.grade,gr]
  rw [← low_trace_iff h e.image_part tie,tr,low_map]

omit [LinearOrder J] in
theorem row_of_grade (h : Laws F) (e : Embedding C F)
    (labels : ∀ x, z (e x) = v x) (gr : F.grade (last z) = C.grade (last v))
    (x) (hx : x ∈ last v) : F.row (last z) (e x) = C.row (last v) x := by
  have tr : last z ∩ univ.map e.toEmbedding = (last v).map e.toEmbedding := by
    rw [← last_map,show z ∘ e.toEmbedding = v from funext labels]
  have tie : F.grade (last z ∩ univ.map e.toEmbedding) = F.grade (last z) := by
    rw [tr,e.grade,gr]
  have hit : e x ∈ last z ∩ univ.map e.toEmbedding := by
    rw [tr]; exact mem_map_of_mem _ hx
  rw [h.agree _ _ e.image_part tie _ hit,tr,e.row]

omit [LinearOrder J] in
/-- Necessity works for any pair of label-preserving embeddings into a
block of the common grade. The images may also meet outside the root. -/
theorem necessary (h : Laws F) (u : Embedding C F) (t : Embedding D F)
    (left : ∀ x, z (u x) = v x) (right : ∀ y, z (t y) = w y)
    (comm : ∀ x, u (i x) = t (j x))
    (gc : F.grade (last z) = C.grade (last v)) (gd : F.grade (last z) = D.grade (last w)) :
    (∀ x, v (i x) = none → C.row (last v) (i x) = D.row (last w) (j x)) ∧
    (Low C (last v) ↔ Low D (last w)) := by
  refine ⟨?_,(low_embedding_iff h u left gc).trans (low_embedding_iff h t right gd).symm⟩
  intro x hx
  have hy : w (j x) = none := by rw [← right,← comm,left,hx]
  rw [← row_of_grade h u left gc _ (by simp [last,hx]),
    ← row_of_grade h t right gd _ (by simp [last,hy]),comm]

/-- Completing the union preserves both the prescribed intersection and
the exact support of the labels. -/
private theorem complete (hc : Admissible C) (hd : Admissible D)
    (comm : i.toEmbedding.trans f = j.toEmbedding.trans g)
    (over : univ.map f ∩ univ.map g = univ.map (i.toEmbedding.trans f))
    (hf : ∀ x, z (f x) = v x) (hg : ∀ y, z (g y) = w y)
    (cover : univ.map f ∪ univ.map g = univ)
    (joined : Joined (Pushout.extend C f) (Pushout.extend D g) (univ.map f) (univ.map g) z F) :
    ∃ k, ∃ (G : Data (Fin k)) (l : Fin k → Mark J) (u : Embedding C G) (t : Embedding D G),
      Amalgam i j v w l u t ∧ G.grade (last l) = C.grade (last v) := by
  let s := Pushout.into (Pushout.side C f hc.laws.whole) joined.left
  let b := Pushout.into (Pushout.side D g hd.laws.whole) joined.right
  have inh : Completion.Inherited s b := by
    intro E hE lt
    rcases (joined.parts E).mp hE with rfl | ⟨sub,_⟩ | ⟨sub,_⟩
    · simp at lt
    · exact .inl sub
    · exact .inr sub
  obtain ⟨k,G,l,adm,leg,supp,u,t,r,old,hu,ht,gr,_⟩ :=
    ExactAmalgam.finish hc hd joined.laws joined.labelled s b inh
  change ∀ x, u x = r (f x) at hu
  change ∀ y, t y = r (g y) at ht
  have eq (x) : f (i x) = g (j x) := DFunLike.congr_fun comm x
  refine ⟨k,G,l,u,t,⟨adm,leg,?_,?_,?_,?_,?_⟩,gr.trans (joined.grade.trans ?_)⟩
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
  · rw [← last_map,show z ∘ f = v from funext hf]
    exact (Pushout.side C f hc.laws.whole).grade _

/-- Equal terminal grades, with an arbitrary common root and no new rounds. -/
theorem amalgamate (hc : Admissible C) (hv : Labelled C v) (hd : Admissible D) (hw : Labelled D w)
    (i : Embedding A C) (j : Embedding A D) (same : ∀ x, v (i x) = w (j x))
    (grade : C.grade (last v) = D.grade (last w))
    (agree : ∀ x, v (i x) = none → C.row (last v) (i x) = D.row (last w) (j x))
    (low : Low C (last v) ↔ Low D (last w)) :
    ∃ k, ∃ (G : Data (Fin k)) (l : Fin k → Mark J) (u : Embedding C G) (t : Embedding D G),
      Amalgam i j v w l u t ∧ G.grade (last l) = C.grade (last v) := by
  obtain ⟨n,f,g,z,F,comm,over,hf,hg,raw,left,right⟩ :=
    Pushout.common hc.laws hd.laws hv hw i j (fun x => (same x).symm)
  obtain ⟨H,h,lab,_,_⟩ := ordinary raw (raw.both left right)
  let u := Pushout.into (Pushout.side C f hc.laws.whole) h.left
  let t := Pushout.into (Pushout.side D g hd.laws.whole) h.right
  have tc : last z ∩ univ.map f = (last v).map u.toEmbedding := by
    rw [← last_map,show z ∘ f = v from funext hf]; rfl
  have td : last z ∩ univ.map g = (last w).map t.toEmbedding := by
    rw [← last_map,show z ∘ g = w from funext hg]; rfl
  have eq (x) : u (i x) = t (j x) := DFunLike.congr_fun comm x
  have compat : Compatible H (univ.map f) (univ.map g) (last z) := by
    constructor
    · rw [tc,td,u.grade,t.grade,grade]
    · intro x hx
      rw [over] at hx
      obtain ⟨blank,root⟩ := mem_inter.mp hx
      obtain ⟨y,_,rfl⟩ := mem_map.mp root
      rw [tc,td]
      change H.row _ (u (i y)) = H.row _ (u (i y))
      rw [u.row,eq,t.row]
      apply agree
      rw [← hf]
      exact (mem_filter.mp blank).2
    · rw [tc,td,low_map u,low_map t]
      exact low
  obtain ⟨G,joined⟩ := join h lab compat
  exact complete hc hd comm over hf hg h.cover joined

/-- The exact finite criterion, with the two side grades already equal. -/
theorem amalgamate_iff (hc : Admissible C) (hv : Labelled C v)
    (hd : Admissible D) (hw : Labelled D w)
    (i : Embedding A C) (j : Embedding A D) (same : ∀ x, v (i x) = w (j x))
    (grade : C.grade (last v) = D.grade (last w)) :
    (∃ k, ∃ (G : Data (Fin k)) (l : Fin k → Mark J) (u : Embedding C G) (t : Embedding D G),
      Amalgam i j v w l u t ∧ G.grade (last l) = C.grade (last v)) ↔
    (∀ x, v (i x) = none → C.row (last v) (i x) = D.row (last w) (j x)) ∧
    (Low C (last v) ↔ Low D (last w)) := by
  constructor
  · rintro ⟨_,_,_,u,t,h,gr⟩
    exact necessary h.admitted.laws u t h.left h.right h.comm gr (gr.trans grade)
  · exact fun h => amalgamate hc hv hd hw i j same grade h.1 h.2

/-- The unique embedding of the empty block. -/
def emptyEmbedding (hc : Laws C) : Embedding (baseData 0) C where
  toEmbedding := ⟨Fin.elim0,fun x => x.elim0⟩
  image_part := by simpa using hc.empty
  part B := by
    have eq : B = ∅ := eq_empty_iff_forall_notMem.mpr fun x => x.elim0
    rw [eq,map_empty]
    exact iff_of_true trivial hc.empty
  grade B := by
    have eq : B = ∅ := eq_empty_iff_forall_notMem.mpr fun x => x.elim0
    rw [eq,map_empty,C.empty,(baseData 0).empty]
  row _ x := x.elim0

/-- Disjoint amalgamation of attaining blocks for the initial match. -/
theorem amalgamate_empty (hc : Admissible C) (hv : Labelled C v)
    (hd : Admissible D) (hw : Labelled D w)
    (grade : C.grade (last v) = D.grade (last w))
    (low : Low C (last v) ↔ Low D (last w)) :
    ∃ k, ∃ (G : Data (Fin k)) (l : Fin k → Mark J) (u : Embedding C G) (t : Embedding D G),
      Amalgam (emptyEmbedding hc.laws) (emptyEmbedding hd.laws) v w l u t ∧
      G.grade (last l) = C.grade (last v) :=
  amalgamate hc hv hd hw _ _ (fun x => x.elim0) grade (fun x => x.elim0) low

end VCSimpler.FO.Unsigned.EqualTerminal
