module

public import VCSimpler.FO.FaceCompletionPair

/-! # Padding by fresh grade-one pairs for families of bounded size
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceCompletion
open Finset UnsignedCode System.LinearLabels Union.Rounds Completion
open scoped Classical
noncomputable section

variable {J : Type} [LinearOrder J] {a c d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
  {P Q R : Stage J}


open scoped ENat

private theorem pair_stamp {l : Fin 2 → Mark J} (lab : Labelled pair l)
    {x y : Fin 2} {i : J} {d : ℕ+} (e : l x = some (i,d)) (p : present i (l y)) :
    l y = some (i,d) := by
  have leg : Legal pair.part pair.grade pair.cuts (mask l i) (seq l i) := lab i univ trivial
  have hit : x ∈ mask l i := by simp [mask,start,e,present]
  have hy : y ∈ mask l i := System.mem_trace.mpr ⟨mem_univ _,p⟩
  have one := pair_grade (show (mask l i).Nonempty from ⟨x,hit⟩)
  have move (t : ℕ) (ht : 1 ≤ t) : Change pair.part pair.grade (mask l i) (seq l i t) :=
    Union.Rounds.reaches leg (one.le.trans ht)
  have xd : x ∈ seq l i d.val := mem_filter.mpr ⟨hit,by simp [times,time,e]⟩
  have nx : x ∉ seq l i (d.val+1) := by
    intro hx
    have b := (mem_filter.mp hx).2
    simp only [times,time,e,ite_true,ENat.natCast_le_natCast] at b
    omega
  have same := pair_rigid (move _ d.property) ⟨x,xd⟩
  have yd : y ∈ seq l i d.val := same.ge hy
  have lo : (d.val : ℕ∞) ≤ time i (l y) := (mem_filter.mp yd).2
  have hi : ¬ ((d.val+1 : ℕ) : ℕ∞) ≤ time i (l y) := by
    intro le
    have whole := pair_rigid (move _ (Nat.le_add_left 1 d.val))
      ⟨y,mem_filter.mpr ⟨hy,le⟩⟩
    exact nx (whole.ge hit)
  cases t : l y with
  | none => simp [t,time] at hi
  | some z =>
    obtain ⟨j,b⟩ := z
    by_cases ji : j = i
    · subst j
      simp only [t,time,ite_true,ENat.natCast_le_natCast] at hi lo
      rw [show b = d from Subtype.ext (by change b.val = d.val; omega)]
    simp [t,time,ji] at hi

theorem pair_labels {l : Fin 2 → Mark J} (lab : Labelled pair l) (x y : Fin 2) : l x = l y := by
  cases a : l x with
  | none =>
    cases b : l y with
    | none => rfl
    | some z =>
      obtain ⟨i,d⟩ := z
      exact a.symm.trans (pair_stamp lab b (by rw [a]; trivial))
  | some z =>
    obtain ⟨i,d⟩ := z
    by_cases p : present i (l y)
    · exact (pair_stamp lab a p).symm
    cases b : l y with
    | none => simp [b,present] at p
    | some z =>
      obtain ⟨j,e⟩ := z
      simp only [b,present] at p
      exact a.symm.trans (pair_stamp lab b (by rw [a]; exact (lt_of_not_ge p).le))

theorem padded_admissible {k : Keep P Q} (h : Admissible P.p) (s : Step k)
    (size : s.cell.card ≤ 2) : Admissible Q.p := by
  apply admissible_iff.mpr
  refine ⟨Q.laws,Q.proper,?_⟩
  intro E he lt a _ A i sub d sm D hd j same
  rcases s.cases E he lt with ⟨U,hu,lu,rfl⟩ | small
  · rw [card_map] at sm
    obtain ⟨u,eq⟩ := k.pull i (sub.trans (map_subset_map.mpr (subset_univ U)))
      (j.le.trans_lt (sm.trans lu))
    have su : u.range ⊆ U := by
      have e : u.toEmbedding.trans k.f = i.toEmbedding := Function.Embedding.ext eq
      apply (map_subset_map (f := k.f)).mp
      rw [Embedding.range,map_map,e]
      exact sub
    obtain ⟨v,hv⟩ := h.copy hu lu u su sm hd j same
    exact ⟨k.push v (sm.trans lu),fun x => (congrArg k.f (hv x)).trans (eq x)⟩
  · have le := (card_le_card small).trans size
    exact trivial_small i hd j same (by omega)

/-- A single new point above the designated generator. Its label agrees
in both coordinates, and all proper parts except those of the new pair
come from the old face. -/
theorem pad_one (h : Admissible P.p) (large : 1 < P.n) (x : Fin P.n) :
    ∃ Q, ∃ k : Keep P Q, ∃ s : Step k, Admissible Q.p ∧ Q.n = P.n + 1 ∧
      ∃ y, y ∉ univ.map k.f ∧ s.cell = {k.f x,y} ∧ Q.l y = P.l x := by
  let i := point P.laws x
  let j := point pair_laws 0
  have eq : pair.grade univ = (baseData 1).grade univ := by simp [baseData,pair]
  obtain ⟨Q,k,s,v,cell,sz,hit⟩ := attach large i large pair_admissible j (by decide) eq
  have adm := padded_admissible h s (by rw [← cell,v.card_range])
  have vx : v 0 = k.f x := hit 0
  have desc : s.cell = {k.f x,v 1} := by
    rw [← cell,Embedding.range,show (univ : Finset (Fin 2)) = {0,1} by decide,
      map_insert,map_singleton,vx]
  refine ⟨Q,k,s,adm,by omega,v 1,?_,desc,?_⟩
  · intro mem
    have sub : s.cell ⊆ univ.map k.f := by
      rw [desc]
      exact insert_subset (mem_map_of_mem _ (mem_univ _)) (singleton_subset_iff.mpr mem)
    have cover := s.cover
    rw [union_eq_left.mpr sub] at cover
    have t : P.n = Q.n := by simpa using congrArg Finset.card cover
    omega
  · have same : Q.l (v 1) = Q.l (v 0) := pair_labels (Q.lab.restrict v) 1 0
    rw [same,vx,k.lab]

theorem pad_to (h : Admissible P.p) (large : 1 < P.n) (x : Fin P.n) {m : ℕ} (le : P.n ≤ m) :
    ∃ Q, ∃ k : Keep P Q, Built k ∧ Admissible Q.p ∧ Q.n = m ∧
      ∀ y ∉ univ.map k.f, Q.l y = P.l x := by
  induction le with
  | refl =>
    exact ⟨P,Keep.refl P,.refl _,h,rfl,by simp [Keep.refl]⟩
  | @step m _ ih =>
    obtain ⟨Q,k,built,adm,eq,marks⟩ := ih
    obtain ⟨R,g,s,hr,sz,y,_,cell,lab⟩ := pad_one adm (large.trans_le k.le) (k.f x)
    refine ⟨R,k.trans g,.step built s,hr,by omega,?_⟩
    intro z fresh
    have mem : z ∈ univ.map g.f ∪ s.cell := by rw [s.cover]; exact mem_univ _
    rcases mem_union.mp mem with old | add
    · obtain ⟨u,_,rfl⟩ := mem_map.mp old
      rw [g.lab]
      apply marks
      intro hu
      apply fresh
      change g.f u ∈ univ.map (k.f.trans g.f)
      rw [← map_map]
      exact mem_map_of_mem _ hu
    rw [cell] at add
    rcases mem_insert.mp add with e | e
    · exact (fresh (e.symm ▸ mem_map_of_mem (k.f.trans g.f) (mem_univ x))).elim
    rw [mem_singleton.mp e,lab,k.lab]

/-- A common target for all boundaries with at most N points, independent
of their number, their labels and the linear order of rounds. -/
theorem pad_bounded (P : Stage J) (large : 1 < P.n) (x : Fin P.n) {N : ℕ} (le : P.n ≤ N)
    {m : ℕ} (enough : budget N N ≤ m) :
    ∃ Q, ∃ k : Keep P Q, Built k ∧ Admissible Q.p ∧ Q.n = m := by
  have h : Above P N := fun _ _ lt ge => False.elim ((lt.trans_le le).not_ge ge)
  obtain ⟨F,k,built,adm,sz⟩ := complete_bounded large le N h
  obtain ⟨Q,g,b,a,e,_⟩ := pad_to adm (large.trans_le k.le) (k.f x) (sz.trans enough)
  exact ⟨Q,k.trans g,built.trans b,a,e⟩

theorem uniform_bounded {T : Type} (family : T → Stage J)
    (large : ∀ t, 1 < (family t).n) (x : ∀ t, Fin (family t).n) {N : ℕ} (le : ∀ t, (family t).n ≤ N)
    (prev : ℕ) :
    ∃ m > prev, ∀ t, ∃ Q, ∃ k : Keep (family t) Q, Built k ∧ Admissible Q.p ∧ Q.n = m := by
  exact ⟨max (prev+1) (budget N N),(Nat.lt_succ_self _).trans_le (le_max_left _ _),
    fun t => pad_bounded _ (large t) (x t) (le t) (le_max_right _ _)⟩

theorem uniform {T : Type} [Fintype T] (family : T → Stage J)
    (large : ∀ t, 1 < (family t).n) (x : ∀ t, Fin (family t).n) (prev : ℕ) :
    ∃ m > prev, ∀ t, ∃ Q, ∃ k : Keep (family t) Q, Built k ∧ Admissible Q.p ∧ Q.n = m := by
  exact uniform_bounded family large x (N := univ.sup fun t => (family t).n)
    (fun t => le_sup (f := fun u => (family u).n) (mem_univ t)) prev

end
end VCSimpler.FO.Unsigned.FaceCompletion
