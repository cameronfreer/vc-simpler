module

public import VCSimpler.FO.UnsignedCompletion
public import VCSimpler.FO.UnsignedUnionRounds

/-! # Disjoint coordinates and ordinary amalgamation of labelled blocks -/

@[expose] public section

namespace VCSimpler.FO

namespace Unsigned.Pushout

open Finset UnsignedCode System.LinearLabels VCSimpler.FO.Unsigned.Union
open VCSimpler.FO.Unsigned.System (trace)
open scoped Classical

variable {a c d n : ℕ} {J : Type} [LinearOrder J]

/-- Coordinates for the union, retaining precisely the stipulated overlap. -/
theorem coordinates (i : Fin a ↪ Fin c) (j : Fin a ↪ Fin d) :
    ∃ n, ∃ (f : Fin c ↪ Fin n) (g : Fin d ↪ Fin n),
      univ.map f ∪ univ.map g = univ ∧
      univ.map f ∩ univ.map g = univ.map (i.trans f) ∧ i.trans f = j.trans g := by
  let X := Fin c ⊕ {y : Fin d // y ∉ Set.range j}
  let e := Fintype.equivFin X
  let f : Fin c ↪ Fin (Fintype.card X) :=
    ⟨fun x => e (.inl x),fun _ _ h => Sum.inl.inj (e.injective h)⟩
  let r : Fin d → X := fun y => if h : y ∈ Set.range j then .inl (i h.choose)
    else .inr ⟨y,h⟩
  have inj : Function.Injective r := by
    intro x y eq
    unfold r at eq
    split at eq <;> split at eq
    · rename_i hx hy
      exact hx.choose_spec.symm.trans ((congrArg j (i.injective (Sum.inl.inj eq))).trans
        hy.choose_spec)
    · contradiction
    · contradiction
    · exact congrArg Subtype.val (Sum.inr.inj eq)
  let g : Fin d ↪ Fin (Fintype.card X) :=
    ⟨fun y => e (r y),e.injective.comp inj⟩
  have comm (x) : f (i x) = g (j x) := by
    change e (.inl (i x)) = e (r (j x))
    have h : j x ∈ Set.range j := ⟨x,rfl⟩
    simp only [r,dite_eq_left h,j.injective h.choose_spec]
  refine ⟨_,f,g,?_,?_,Function.Embedding.ext comm⟩
  · apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rcases x with x | ⟨x,hx⟩
    · exact mem_union_left _ (mem_map_of_mem f (mem_univ x))
    · apply mem_union_right
      refine mem_map.mpr ⟨x,mem_univ _,?_⟩
      change e (r x) = _
      simp only [r,dite_eq_right hx]
  · ext z
    constructor
    · intro hz
      obtain ⟨u,v⟩ := mem_inter.mp hz
      obtain ⟨x,_,rfl⟩ := mem_map.mp u
      obtain ⟨y,_,eq⟩ := mem_map.mp v
      by_cases h : y ∈ Set.range j
      · obtain ⟨t,rfl⟩ := h
        exact mem_map.mpr ⟨t,mem_univ _,(comm t).trans eq⟩
      · have h' : r y = .inl x := e.injective eq
        rw [show r y = .inr ⟨y,h⟩ from dite_eq_right h] at h'
        contradiction
    · intro hz
      obtain ⟨x,_,rfl⟩ := mem_map.mp hz
      exact mem_inter.mpr ⟨mem_map_of_mem f (mem_univ (i x)),
        mem_map.mpr ⟨j x,mem_univ _,(comm x).symm⟩⟩

section Extend

variable (p : Data (Fin c)) (f : Fin c ↪ Fin n)

noncomputable def cell (U : Finset (Fin c)) (x : Fin n) : ℕ :=
  if h : x ∈ Set.range f then p.row U h.choose else 0

private theorem cell_eq (U : Finset (Fin c)) (x : Fin c) :
    cell p f U (f x) = p.row U x := by
  have h : f x ∈ Set.range f := ⟨x,rfl⟩
  simp only [cell,dite_eq_left h,f.injective h.choose_spec]

/-- A table on the ambient space, testing only parts inside the given side. -/
noncomputable def extend : Data (Fin n) where
  part B := ∃ U, p.part U ∧ U.map f = B
  grade B := if h : ∃ U : Finset (Fin c), U.map f = B then p.grade h.choose else B.card
  row B := if h : ∃ U : Finset (Fin c), U.map f = B then cell p f h.choose else (cardinalBlock n).row B
  empty := by
    split
    · rename_i h
      have eq : h.choose = ∅ := map_injective f (h.choose_spec.trans (map_empty f).symm)
      rw [eq,p.empty]
    · exact card_empty
  bound B := by
    split
    · rename_i h
      exact (p.bound _).trans (le_of_eq ((card_map ..).symm.trans (congrArg Finset.card h.choose_spec)))
    · exact le_rfl
  positive := by
    intro B x hx
    split
    · rename_i h
      rw [← h.choose_spec] at hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      rw [cell_eq]
      exact p.positive hy
    · exact (cardinalBlock n).positive hx
  le := by
    intro B x hx
    split
    · rename_i h
      rw [← h.choose_spec] at hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      rw [cell_eq]
      exact p.le hy
    · exact (cardinalBlock n).le hx
  outside := by
    intro B x hx
    split
    · rename_i h
      unfold cell
      split
      · rename_i hy
        apply p.outside
        intro bad
        apply hx
        rw [← h.choose_spec]
        exact mem_map.mpr ⟨_,bad,hy.choose_spec⟩
      · rfl
    · exact (cardinalBlock n).outside hx

noncomputable def side (h : p.part univ) : Embedding p (extend p f) where
  toEmbedding := f
  image_part := ⟨_,h,rfl⟩
  part B := by
    refine ⟨fun t => ⟨B,t,rfl⟩,?_⟩
    rintro ⟨U,hu,e⟩
    exact map_injective f e ▸ hu
  grade B := by
    have t : ∃ U : Finset (Fin c), U.map f = B.map f := ⟨B,rfl⟩
    simp only [extend,dite_eq_left t,map_injective f t.choose_spec]
  row B x := by
    have t : ∃ U : Finset (Fin c), U.map f = B.map f := ⟨B,rfl⟩
    simp only [extend,dite_eq_left t,map_injective f t.choose_spec,cell_eq]

end Extend

section Transfer

variable {p : Data (Fin c)} {F : Data (Fin n)} (e : Embedding p F)
  (inside : ∀ B, F.part B → B ⊆ e.range)

include inside in
private theorem move {B W} (h : Change p.part p.grade B W) :
    Change F.part F.grade (B.map e.toEmbedding) (W.map e.toEmbedding) := by
  refine ⟨map_subset_map.mpr h.1,?_⟩
  intro A E ha he sub grade fixed
  obtain ⟨U,_,rfl⟩ := subset_map_iff.mp (inside A ha)
  obtain ⟨V,_,rfl⟩ := subset_map_iff.mp (inside E he)
  rw [← map_inter,← map_inter,e.grade,e.grade] at grade
  rw [← map_inter,← map_inter] at fixed ⊢
  exact congrArg (Finset.map e.toEmbedding) (h.2 ((e.part _).mpr ha) ((e.part _).mpr he)
    (map_subset_map.mp sub) grade (map_injective _ fixed))

include inside in
private theorem mapLegal {B r} (h : Legal p.part p.grade p.cuts B r) :
    Legal F.part F.grade F.cuts (B.map e.toEmbedding) (fun t => (r t).map e.toEmbedding) := by
  constructor
  · exact fun t ht => congrArg (Finset.map _) (h.positive t ht)
  · exact fun t => map_subset_map.mpr (h.nested t)
  · rw [e.grade]
    rcases h.cap with low | high
    · left
      intro t ht
      rw [low t ht,e.map_cuts]
    · exact Or.inr fun t ht => congrArg (Finset.map _) (high t ht)
  · rw [e.grade]
    exact move e inside h.start
  · rw [e.grade]
    exact fun t ht => move e inside (h.step t ht)

theorem onSide {z : Fin n → Mark J} {w : Fin c → Mark J} (f : Fin c ↪ Fin n)
    (laws : Laws p) (lab : Labelled p w) (eq : ∀ x, z (f x) = w x) :
    OnSide (extend p f) (univ.map f) z := by
  have sub : ∀ B, (extend p f).part B → B ⊆ (side p f laws.whole).range := by
    rintro B ⟨U,_,rfl⟩
    exact map_subset_map.mpr (subset_univ U)
  intro i
  have h := mapLegal (side p f laws.whole) sub (lab i _ laws.whole)
  change Legal _ _ _ ((trace (start w i) univ).map f)
    (fun t => (cut (trace (start w i) univ) (fun x => time i (w x)) t).map f) at h
  have tr : trace (start z i) (univ.map f) = (trace (start w i) univ).map f := by
    unfold trace
    rw [filter_map]
    apply congrArg (Finset.map f)
    apply filter_congr
    intro x _
    change present i (z (f x)) ↔ present i (w x)
    rw [eq]
  rw [tr]
  have ce : cut ((trace (start w i) univ).map f) (Rounds.times z i) =
      fun t => (cut (trace (start w i) univ) (fun x => time i (w x)) t).map f := by
    funext t
    unfold cut Tables.threshold
    rw [filter_map]
    apply congrArg (Finset.map f)
    apply filter_congr
    intro x _
    simp only [Function.comp_apply,Rounds.times,eq]
  rw [ce]
  exact h

theorem presented (f : Fin c ↪ Fin n) (h : Laws p) :
    Presented (extend p f) (univ.map f) := by
  refine ⟨c,f,rfl,?_⟩
  have eq : p = enumerate (extend p f) f := (side p f h.whole).eq_pullback
  exact eq ▸ h

noncomputable def into {G : Data (Fin n)} (s : SameOn F G e.range) : Embedding p G where
  toEmbedding := e.toEmbedding
  image_part := (s.part _ (Subset.refl _)).mp e.image_part
  part B := (e.part B).trans (s.part _ (map_subset_map.mpr (subset_univ B)))
  grade B := (s.grade _ (map_subset_map.mpr (subset_univ B))).symm.trans (e.grade B)
  row B x := by
    by_cases hx : x ∈ B
    · exact (s.row _ (map_subset_map.mpr (subset_univ B)) _
        ((mem_map' _).mpr hx)).symm.trans (e.row B x)
    rw [G.outside ((mem_map' _).not.mpr hx),p.outside hx]

end Transfer

/-- The two restrictions to the common coordinates are the same table. -/
theorem sameOn {A : Data (Fin a)} {F G : Data (Fin n)} (i : Embedding A F)
    (j : Embedding A G) (eq : i.toEmbedding = j.toEmbedding) : SameOn F G i.range := by
  constructor
  · intro B sub
    obtain ⟨U,_,rfl⟩ := subset_map_iff.mp sub
    rw [← i.part,eq,← j.part]
  · intro B sub
    obtain ⟨U,_,rfl⟩ := subset_map_iff.mp sub
    rw [i.grade,eq,j.grade]
  · intro B sub x hx
    obtain ⟨U,_,rfl⟩ := subset_map_iff.mp sub
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact (i.row U y).trans (by rw [eq]; exact (j.row U y).symm)

omit [LinearOrder J] in
theorem pasteLabels {i : Fin a ↪ Fin c} {j : Fin a ↪ Fin d}
    {f : Fin c ↪ Fin n} {g : Fin d ↪ Fin n}
    (over : univ.map f ∩ univ.map g = univ.map (i.trans f)) (comm : i.trans f = j.trans g)
    {v : Fin c → Mark J} {w : Fin d → Mark J} (agree : ∀ x, w (j x) = v (i x)) :
    ∃ z : Fin n → Mark J, (∀ x, z (f x) = v x) ∧ ∀ y, z (g y) = w y := by
  let z := fun x => if h : x ∈ Set.range f then v h.choose else
    if k : x ∈ Set.range g then w k.choose else none
  have left (x) : z (f x) = v x := by
    have h : f x ∈ Set.range f := ⟨x,rfl⟩
    simp only [z,dite_eq_left h,f.injective h.choose_spec]
  refine ⟨z,left,?_⟩
  intro y
  by_cases h : g y ∈ Set.range f
  · obtain ⟨x,hx⟩ := h
    have m : g y ∈ univ.map f ∩ univ.map g :=
      mem_inter.mpr ⟨mem_map.mpr ⟨x,mem_univ _,hx⟩,mem_map_of_mem g (mem_univ _)⟩
    rw [over] at m
    obtain ⟨t,_,ht⟩ := mem_map.mp m
    have eq : j t = y := g.injective (by rw [comm] at ht; exact ht)
    exact (congrArg z ht.symm).trans ((left _).trans
      ((agree t).symm.trans (congrArg w eq)))
  · have k : g y ∈ Set.range g := ⟨y,rfl⟩
    simp only [z,dite_eq_right h,dite_eq_left k,g.injective k.choose_spec]

/-- The common coordinates, compatible labels and raw table are available
before the crossing rows are chosen. -/
theorem common {A : Data (Fin a)} {C : Data (Fin c)} {D : Data (Fin d)}
    {v : Fin c → Mark J} {w : Fin d → Mark J}
    (hc : Laws C) (hd : Laws D) (hv : Labelled C v) (hw : Labelled D w)
    (i : Embedding A C) (j : Embedding A D) (agree : ∀ x, w (j x) = v (i x)) :
    ∃ n, ∃ (f : Fin c ↪ Fin n) (g : Fin d ↪ Fin n) (z : Fin n → Mark J)
      (F : Data (Fin n)),
      i.toEmbedding.trans f = j.toEmbedding.trans g ∧
      univ.map f ∩ univ.map g = univ.map (i.toEmbedding.trans f) ∧
      (∀ x, z (f x) = v x) ∧ (∀ y, z (g y) = w y) ∧
      Raw (extend C f) (extend D g) (univ.map f) (univ.map g) F ∧
      OnSide (extend C f) (univ.map f) z ∧ OnSide (extend D g) (univ.map g) z := by
  obtain ⟨n,f,g,cover,over,comm⟩ := coordinates i.toEmbedding j.toEmbedding
  obtain ⟨z,hf,hg⟩ := pasteLabels over comm agree
  let u := i.trans (side C f hc.whole)
  let t := j.trans (side D g hd.whole)
  have same : SameOn (extend C f) (extend D g) (univ.map f ∩ univ.map g) := by
    rw [over]
    exact sameOn u t comm
  have root : (extend C f).part (univ.map f ∩ univ.map g) := by
    rw [over]
    exact u.image_part
  obtain ⟨F,raw⟩ := raw_union (presented f hc) (presented g hd) cover root same
  exact ⟨n,f,g,z,F,comm,over,hf,hg,raw,onSide f hc hv hf,onSide g hd hw hg⟩

omit [LinearOrder J] in
theorem gradeLast {p : Data (Fin c)} {G : Data (Fin n)} {z : Fin n → Mark J}
    (e : Embedding p G) : G.grade (Rounds.last z ∩ univ.map e.toEmbedding) =
      p.grade (Rounds.last (z ∘ e.toEmbedding)) := by
  rw [← last_map,e.grade]

/-- Ordinary labelled amalgamation before completion, retaining the left final
 grade when the right final grade is attained on the overlap. -/
theorem rawUnion (J : Type) [LinearOrder J] : Completion.RawUnion J := by
  intro P a d A D w hd hw _ _ i j agree
  obtain ⟨n,f,g,z,F,comm,over,hf,hg,raw,left,right⟩ :=
    common P.laws hd.laws P.lab hw i j agree
  obtain ⟨G,h,lab,_,_⟩ := Rounds.ordinary raw (raw.both left right)
  refine ⟨n,G,z,h.laws,lab,into (side P.p f P.laws.whole) h.left,
    into (side D g hd.laws.whole) h.right,?_,hf,hg,fun x => DFunLike.congr_fun comm x,?_⟩
  · intro E he lt
    rcases (h.parts E).mp he with rfl | ⟨s,_⟩ | ⟨s,_⟩
    · simp at lt
    · exact Or.inl s
    · exact Or.inr s
  · intro tie
    have lv : z ∘ f = P.l := funext hf
    have rightLabel : z ∘ g = w := funext hg
    have rt : z ∘ (i.toEmbedding.trans f) = w ∘ j.toEmbedding := by
      rw [comm]
      exact funext fun x => hg _
    have gr (p : Data (Fin d)) (hp : p.part univ) :
        (extend p g).grade (Rounds.last z ∩ univ.map g) = p.grade (Rounds.last w) :=
      (gradeLast (z := z) (side p g hp)).trans (by change p.grade (Rounds.last (z ∘ g)) = _; rw [rightLabel])
    have commonGrade : (extend P.p f).grade (Rounds.last z ∩ (univ.map f ∩ univ.map g)) =
        A.grade (Rounds.last (w ∘ j.toEmbedding)) := by
      rw [over,← rt]
      exact gradeLast (i.trans (side P.p f P.laws.whole))
    refine (h.case_a ((gr D hd.laws.whole).trans (tie.trans commonGrade.symm))).trans ?_
    rw [← lv]
    exact gradeLast (side P.p f P.laws.whole)

theorem amalgamation (lift : Completion.LiftLabels J) : Amalgamation J :=
  Completion.amalgamation (rawUnion J) lift

theorem generic [Countable J] (lift : Completion.LiftLabels J) :
    ∃ (s : System ℕ) (marks : ℕ → Mark J), Generic s marks :=
  exists_generic (amalgamation lift)

end Unsigned.Pushout

end VCSimpler.FO
