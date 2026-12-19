module

public import VCSimpler.FO.UnsignedChain
public import VCSimpler.FO.UnsignedUnionRounds
public import VCSimpler.FO.UnsignedAdmissionFinite

/-! # Completing labelled unions by descending sizes of retained parts -/

@[expose] public section

namespace VCSimpler.FO

open Finset UnsignedCode Unsigned.System.LinearLabels
open VCSimpler.FO.Unsigned.Union (last_map)
open VCSimpler.FO.Unsigned.Union.Rounds (last)
open scoped Classical

namespace Unsigned.Completion

variable {J : Type} [LinearOrder J] {a d : ℕ}

structure Stage (J : Type) [LinearOrder J] where
  n : ℕ
  p : Data (Fin n)
  l : Fin n → Mark J
  laws : Laws p
  lab : Labelled p l
  proper : ∀ m, m < n → ∀ q : Data (Fin m), Embedding q p → Admissible q

/-- The whole old carrier need no longer be closed. -/
structure Keep (P Q : Stage J) where
  f : Fin P.n ↪ Fin Q.n
  lab : ∀ x, Q.l (f x) = P.l x
  part : ∀ B : Finset (Fin P.n), B.card < P.n → (P.p.part B ↔ Q.p.part (B.map f))
  grade : ∀ B, Q.p.grade (B.map f) = P.p.grade B
  row : ∀ B x, Q.p.row (B.map f) (f x) = P.p.row B x
  finalGrade : Q.p.grade (last Q.l) = P.p.grade (last P.l)
  finalRow : ∀ x ∈ last P.l, Q.p.row (last Q.l) (f x) = P.p.row (last P.l) x

variable {P Q R : Stage J}

namespace Keep

def refl (P : Stage J) : Keep P P where
  f := Function.Embedding.refl _
  lab _ := rfl
  part := by simp
  grade := by simp
  row := by simp
  finalGrade := rfl
  finalRow _ _ := rfl

theorem le (k : Keep P Q) : P.n ≤ Q.n := by
  simpa using Fintype.card_le_of_injective _ k.f.injective

def trans (k : Keep P Q) (g : Keep Q R) : Keep P R where
  f := k.f.trans g.f
  lab x := (g.lab _).trans (k.lab x)
  part B lt := by
    rw [← map_map, k.part B lt]
    exact g.part _ (by simpa using lt.trans_le k.le)
  grade B := by rw [← map_map, g.grade, k.grade]
  row B x := by rw [← map_map]; exact (g.row _ _).trans (k.row _ _)
  finalGrade := g.finalGrade.trans k.finalGrade
  finalRow x hx := (g.finalRow _ (by simpa [last,k.lab] using hx)).trans (k.finalRow x hx)

def push (k : Keep P Q) {A : Data (Fin a)} (i : Embedding A P.p) (lt : a < P.n) :
    Embedding A Q.p where
  toEmbedding := i.toEmbedding.trans k.f
  image_part := by
    rw [← map_map]
    exact (k.part _ (by simpa using lt)).mp i.image_part
  part B := by
    rw [← map_map, i.part]
    exact k.part _ (by simpa using (show B.card ≤ a by simpa using card_le_univ B).trans_lt lt)
  grade B := by rw [← map_map, k.grade, i.grade]
  row B x := by rw [← map_map]; exact (k.row _ _).trans (i.row _ _)

theorem pull (k : Keep P Q) {A : Data (Fin a)} (i : Embedding A Q.p)
    (sub : i.range ⊆ univ.map k.f) (lt : a < P.n) :
    ∃ j : Embedding A P.p, ∀ x, k.f (j x) = i x := by
  obtain ⟨g,eq⟩ := Atlas.factor sub
  have pt (B : Finset (Fin a)) : P.p.part (B.map g) ↔ Q.p.part (B.map i.toEmbedding) := by
    rw [k.part _ (by simpa using (show B.card ≤ a by simpa using card_le_univ B).trans_lt lt),
      map_map, eq]
  have ev (x) : k.f (g x) = i x := DFunLike.congr_fun eq x
  exact ⟨⟨g, (pt _).mpr i.image_part, fun B => (i.part B).trans (pt B).symm,
    fun B => by rw [← k.grade, map_map, eq, i.grade],
    fun B x => by rw [← k.row, map_map, eq, ev, i.row]⟩, ev⟩

def Old (k : Keep P Q) (b : ℕ) : Prop :=
  ∀ E : Finset (Fin Q.n), Q.p.part E → E.card < Q.n → b ≤ E.card →
    ∃ U, P.p.part U ∧ U.card < P.n ∧ U.map k.f = E

theorem Old.trans {k : Keep P Q} {g : Keep Q R} {b : ℕ}
    (h : k.Old b) (t : g.Old b) : (k.trans g).Old b := by
  intro E he lt le
  obtain ⟨U,hu,lu,rfl⟩ := t E he lt le
  obtain ⟨V,hv,lv,rfl⟩ := h U hu lu (by simpa using le)
  exact ⟨V,hv,lv,(map_map ..).symm⟩

end Keep

def Attach (J : Type) [LinearOrder J] : Prop :=
  ∀ (P : Stage J) (E : Finset (Fin P.n)), P.p.part E → E.card < P.n →
    ∀ {a d} {A : Data (Fin a)} (i : Embedding A P.p), i.range ⊆ E →
    ∀ {D : Data (Fin d)}, d < E.card → Admissible D →
    ∀ j : Embedding A D, D.grade univ = A.grade univ →
    ∃ Q, ∃ (k : Keep P Q), k.Old E.card ∧ ∃ f : Embedding D Q.p, ∀ x, f (j x) = k.f (i x)

private abbrev Code (P : Stage J) :=
  Σ a : Fin P.n, Σ A : Data (Fin a.val), Σ d : Fin P.n, Σ D : Data (Fin d.val),
    Embedding A P.p × Embedding A D

attribute [local instance] AdmissionSearch.embeddings

private def Active (b : ℕ) : Code P → Prop
  | ⟨_,A,d,D,i,_⟩ => Admissible D ∧ D.grade univ = A.grade univ ∧ d.val < b ∧
      ∃ E, P.p.part E ∧ E.card < P.n ∧ E.card = b ∧ i.range ⊆ E

private def Met (k : Keep P Q) : Code P → Prop
  | ⟨_,_,_,D,i,j⟩ => ∃ f : Embedding D Q.p, ∀ x, f (j x) = k.f (i x)

private theorem batch (attach : Attach J) (P : Stage J) (b : ℕ) (s : Finset (Code P)) :
    ∃ Q, ∃ (k : Keep P Q), k.Old b ∧ ∀ r ∈ s, Active b r → Met k r := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨P, Keep.refl P, fun E he lt _ => ⟨E,he,lt,by simp [Keep.refl]⟩, by simp⟩
  | @insert r s _ ih =>
    obtain ⟨Q,k,old,done⟩ := ih
    by_cases act : Active b r
    · obtain ⟨a,A,d,D,i,j⟩ := r
      obtain ⟨hd,same,sm,E,he,lt,sz,sub⟩ := act
      have sb : (k.push i a.isLt).range ⊆ E.map k.f := by
        rw [Embedding.range, Keep.push, ← map_map]
        exact map_subset_map.mpr sub
      obtain ⟨R,g,prev,f,hf⟩ := attach Q _ ((k.part E lt).mp he)
        (by simpa using lt.trans_le k.le) _ sb (by simpa [sz] using sm) hd j same
      rw [card_map, sz] at prev
      refine ⟨R,k.trans g,old.trans prev,?_⟩
      intro t ht ha
      rcases mem_insert.mp ht with rfl | h
      · exact ⟨f,hf⟩
      · obtain ⟨a',A',d',D',i',j'⟩ := t
        obtain ⟨u,hu⟩ := done _ h ha
        exact ⟨g.push u (d'.isLt.trans_le k.le), fun x => congrArg g.f (hu x)⟩
    · exact ⟨Q,k,old,fun t ht ha => done t ((mem_insert.mp ht).resolve_left
        (fun eq => act (eq ▸ ha))) ha⟩

def Above (P : Stage J) (b : ℕ) : Prop :=
  ∀ E : Finset (Fin P.n), P.p.part E → E.card < P.n → b ≤ E.card →
    ∀ {a d} {A : Data (Fin a)} (i : Embedding A P.p), i.range ⊆ E →
    ∀ {D : Data (Fin d)}, d < E.card → Admissible D →
    ∀ j : Embedding A D, D.grade univ = A.grade univ →
    ∃ f : Embedding D P.p, ∀ x, f (j x) = i x

theorem descend (attach : Attach J) {b : ℕ} (h : Above P (b+1)) :
    ∃ Q, ∃ _ : Keep P Q, Above Q b := by
  have : Finite (Code P) := by unfold Code; infer_instance
  let _ := Fintype.ofFinite (Code P)
  obtain ⟨Q,k,old,done⟩ := batch attach P b univ
  refine ⟨Q,k,?_⟩
  intro E he lt ge a d A i sub D sm hd j same
  obtain ⟨U,hu,lu,rfl⟩ := old E he lt ge
  rw [card_map] at ge sm
  have ai : a < P.n := by
    have ha := card_le_card sub
    rw [Embedding.card_range, card_map] at ha
    exact ha.trans_lt lu
  obtain ⟨u,eq⟩ := k.pull i (sub.trans (map_subset_map.mpr (subset_univ U))) ai
  have su : u.range ⊆ U := by
    have e : u.toEmbedding.trans k.f = i.toEmbedding := Function.Embedding.ext eq
    apply (map_subset_map (f := k.f)).mp
    rw [Embedding.range, map_map, e]
    exact sub
  rcases ge.eq_or_lt with sz | gt
  · let r : Code P := ⟨⟨a,ai⟩,A,⟨d,sm.trans lu⟩,D,u,j⟩
    obtain ⟨f,hf⟩ := done r (mem_univ _) ⟨hd,same,sz.symm ▸ sm,U,hu,lu,sz.symm,su⟩
    exact ⟨f,fun x => (hf x).trans (eq x)⟩
  · obtain ⟨f,hf⟩ := h U hu lu gt u su sm hd j same
    exact ⟨k.push f (sm.trans lu),fun x => (congrArg k.f (hf x)).trans (eq x)⟩

theorem completeAbove (attach : Attach J) (b : ℕ) (h : Above P b) :
    ∃ Q, ∃ _ : Keep P Q, Admissible Q.p := by
  induction b generalizing P with
  | zero =>
    exact ⟨P,Keep.refl P,admissible_iff.mpr ⟨P.laws,P.proper,
      fun E he lt _ _ _ i sub _ sm _ hd j same => h E he lt (Nat.zero_le _) i sub sm hd j same⟩⟩
  | succ b ih =>
    obtain ⟨Q,k,hq⟩ := descend attach h
    obtain ⟨R,g,hr⟩ := ih hq
    exact ⟨R,k.trans g,hr⟩

theorem complete (attach : Attach J) (P : Stage J) :
    ∃ Q, ∃ _ : Keep P Q, Admissible Q.p :=
  completeAbove attach P.n fun _ _ lt ge => False.elim (lt.not_ge ge)

/-- Retain the whole and precisely the proper parts smaller than the old carrier. -/
def trim {n : ℕ} (p : Data (Fin n)) (b : ℕ) : Data (Fin n) :=
  { p with part := fun E => p.part E ∧ (E = univ ∨ E.card < b) }

section Trim

variable {n b : ℕ} {p : Data (Fin n)} {l : Fin n → Mark J}

private theorem smallPart {E : Finset (Fin n)} (h : (trim p b).part E) (ne : E ≠ univ) :
    E.card < b := h.2.resolve_left ne

theorem trim_laws (h : Laws p) (hb : 1 < b) : Laws (trim p b) := by
  have keep {A D} (ha : (trim p b).part A) (ne : A ≠ univ) (hd : p.part D) :
      (trim p b).part (A ∩ D) :=
    ⟨h.inter ha.1 hd, Or.inr ((card_le_card inter_subset_left).trans_lt (smallPart ha ne))⟩
  refine ⟨⟨h.empty,Or.inr (by simp; omega)⟩,⟨h.whole,Or.inl rfl⟩,
    fun x => ⟨h.single x,Or.inr (by simpa using hb)⟩, ?_,
    fun B A ha => h.mono B A ha.1, fun B A ha => (h.legal B A ha.1).forget (fun _ t => t.1),
    fun B A ha => h.agree B A ha.1, ?_⟩
  · intro A D ha hd
    by_cases eq : A = univ
    · simpa [eq] using hd
    exact keep ha eq hd.1
  · intro B A ha
    by_cases eq : A = univ
    · subst A
      exact Lifts.whole (subset_univ _)
    exact (h.lifts B A ha.1).forget (fun _ t => t.1) (fun _ => keep ha eq)

theorem trim_labelled (h : Labelled p l) : Labelled (trim p b) l :=
  fun i C hc => (h i C hc.1).forget (fun _ t => t.1)

def intoTrim {A : Data (Fin a)} (i : Embedding A p) (lt : a < b) :
    Embedding A (trim p b) where
  toEmbedding := i.toEmbedding
  image_part := ⟨i.image_part, Or.inr (by simpa using lt)⟩
  part B := ⟨fun h => ⟨(i.part B).mp h, Or.inr (by
    simpa using (show B.card ≤ a by simpa using card_le_univ B).trans_lt lt)⟩,
    fun h => (i.part B).mpr h.1⟩
  grade := i.grade
  row := i.row

def fromTrim {A : Data (Fin a)} (i : Embedding A (trim p b)) (lt : a < b) :
    Embedding A p where
  toEmbedding := i.toEmbedding
  image_part := i.image_part.1
  part B := ⟨fun h => ((i.part B).mp h).1,fun h => (i.part B).mpr ⟨h, Or.inr (by
    simpa using (show B.card ≤ a by simpa using card_le_univ B).trans_lt lt)⟩⟩
  grade := i.grade
  row := i.row

/-- Factor an embedded block through a containing side, including equality. -/
theorem factorSide {A : Data (Fin a)} {D : Data (Fin d)} (i : Embedding A p)
    (j : Embedding D p) (sub : i.range ⊆ j.range) :
    ∃ f : Embedding A D, ∀ x, j (f x) = i x := by
  obtain ⟨g,eq⟩ := Atlas.factor sub
  have ev (x) : j (g x) = i x := DFunLike.congr_fun eq x
  refine ⟨⟨g,?_,?_,?_,?_⟩,ev⟩
  · rw [j.part, map_map, eq]
    exact i.image_part
  · intro B
    rw [j.part, map_map, eq, i.part]
  · intro B
    rw [← j.grade, map_map, eq, i.grade]
  · intro B x
    rw [← j.row, map_map, eq, ev, i.row]

/-- Every proper part of the raw union is inherited from a side. -/
def Inherited {C : Data (Fin a)} {D : Data (Fin d)} (f : Embedding C p)
    (g : Embedding D p) : Prop :=
  ∀ E : Finset (Fin n), p.part E → E.card < n → E ⊆ f.range ∨ E ⊆ g.range

theorem attach_trim {D : Data (Fin d)} (hd : Admissible D) (sm : d < b) (lt : b < P.n)
    (h : Laws p) (lab : Labelled p l) (f : Embedding P.p p) (g : Embedding D p)
    (hf : ∀ x, l (f x) = P.l x) (sides : Inherited f g)
    (tie : p.grade (last l) = P.p.grade (last P.l)) :
    ∃ Q, ∃ k : Keep P Q, k.Old b ∧ ∃ u : Embedding D Q.p,
      ∀ x y, g x = f y → u x = k.f y := by
  have proper : ∀ m, m < n → ∀ q : Data (Fin m), Embedding q (trim p P.n) → Admissible q := by
    intro m lm q i
    have ne : i.range ≠ univ := by
      intro eq
      have := i.card_range
      rw [eq, card_univ, Fintype.card_fin] at this
      omega
    have small : m < P.n := by
      simpa using smallPart (show (trim p P.n).part i.range from i.image_part) ne
    let r := fromTrim i small
    rcases sides r.range r.image_part (by simpa using lm) with sub | sub
    · obtain ⟨u,_⟩ := factorSide r f sub
      exact P.proper m small q u
    · obtain ⟨u,_⟩ := factorSide r g sub
      exact hd.of_embedding u
  let Q : Stage J := ⟨n,trim p P.n,l,trim_laws h (by omega),trim_labelled lab,proper⟩
  have tr : (last P.l).map f.toEmbedding = last l ∩ f.range := by
    have eq : l ∘ f.toEmbedding = P.l := funext hf
    rw [← eq,last_map]
    rfl
  have row (x) (hx : x ∈ last P.l) : p.row (last l) (f x) = P.p.row (last P.l) x := by
    have ge : p.grade (last l ∩ f.range) = p.grade (last l) := by rw [← tr,f.grade,tie]
    have mem : f x ∈ last l ∩ f.range := by rw [← tr]; exact mem_map_of_mem f.toEmbedding hx
    rw [h.agree _ f.range f.image_part ge _ mem,← tr,f.row]
  let k : Keep P Q := ⟨f.toEmbedding,hf,fun B lb =>
    ⟨fun t => ⟨(f.part B).mp t,Or.inr (by simpa using lb)⟩,
     fun t => (f.part B).mpr t.1⟩,f.grade,f.row,tie,row⟩
  refine ⟨Q,k,?_,intoTrim g (sm.trans lt),fun _ _ e => e⟩
  intro E he le ge
  have ne : E ≠ univ := by
    intro eq
    rw [eq,card_univ,Fintype.card_fin] at le
    exact le.false
  have small := smallPart (show (trim p P.n).part E from he) ne
  rcases sides E he.1 le with sub | sub
  · obtain ⟨U,_,rfl⟩ := subset_map_iff.mp sub
    exact ⟨U,(f.part U).mpr he.1,by simpa using small,rfl⟩
  · have := card_le_card sub
    rw [Embedding.card_range] at this
    omega

end Trim

/-- Label lifting is needed only for proper, equal-final-grade extensions. -/
def LiftLabels (J : Type) [LinearOrder J] : Prop :=
  ∀ {a d} {A : Data (Fin a)} {D : Data (Fin d)} {u : Fin a → Mark J},
    Admissible A → Labelled A u → Admissible D → a < d →
    ∀ j : Embedding A D, D.grade univ = A.grade univ →
    ∃ w : Fin d → Mark J, Labelled D w ∧ (∀ x, w (j x) = u x) ∧
      D.grade (last w) = A.grade (last u)

/-- Only incomparable sides need a raw union. The old side can itself be
an unfinished union. No admissibility of the resulting whole is required. -/
def RawUnion (J : Type) [LinearOrder J] : Prop :=
  ∀ (P : Stage J) {a d} {A : Data (Fin a)} {D : Data (Fin d)} {w : Fin d → Mark J},
    Admissible D → Labelled D w → a < P.n → a < d →
    ∀ (i : Embedding A P.p) (j : Embedding A D), (∀ x, w (j x) = P.l (i x)) →
    ∃ n, ∃ (F : Data (Fin n)) (z : Fin n → Mark J), Laws F ∧ Labelled F z ∧
      ∃ (f : Embedding P.p F) (g : Embedding D F), Inherited f g ∧
        (∀ x, z (f x) = P.l x) ∧ (∀ x, z (g x) = w x) ∧ (∀ x, f (i x) = g (j x)) ∧
        (D.grade (last w) = A.grade (last (w ∘ j.toEmbedding)) →
          F.grade (last z) = P.p.grade (last P.l))

private theorem onto_of_eq {A : Data (Fin a)} {D : Data (Fin d)}
    (i : Embedding A D) (eq : a = d) : Function.Surjective i := by
  subst d
  exact Finite.injective_iff_surjective.mp i.toEmbedding.injective

theorem attach (raw : RawUnion J) (lift : LiftLabels J) : Attach J := by
  intro P E he lt a d A i sub D sm hd j same
  have ai := j.le.trans_lt (sm.trans lt)
  rcases j.le.eq_or_lt with eq | ad
  · obtain ⟨u,hu⟩ := j.inverse (onto_of_eq j eq) (P.proper _ ai _ i).laws
    exact ⟨P,Keep.refl P,fun B hb lb _ => ⟨B,hb,lb,by simp [Keep.refl]⟩,
      u.trans i,fun x => congrArg i.toEmbedding (hu x)⟩
  obtain ⟨w,hw,agree,final⟩ := lift (P.proper _ ai _ i) (P.lab.restrict i) hd ad j same
  obtain ⟨n,F,z,h,lab,f,g,sides,hf,_,comm,tie⟩ := raw P hd hw ai ad i j agree
  obtain ⟨Q,k,old,u,hu⟩ := attach_trim hd sm lt h lab f g hf sides
    (tie (by rw [show w ∘ j.toEmbedding = P.l ∘ i.toEmbedding from funext agree]; exact final))
  exact ⟨Q,k,old,u,fun x => hu _ _ (comm x).symm⟩

private theorem full_admitted {n} {A : Data (Fin a)} {F : Data (Fin n)}
    (ha : Admissible A) (f : Embedding A F) (eq : a = n) : Admissible F := by
  obtain ⟨g,_⟩ := f.inverse (onto_of_eq f eq) ha.laws
  exact ha.of_embedding g

/-- Finish an initial raw union while preserving both sides as closed embeddings. -/
theorem finish (step : Attach J) {n} {C : Data (Fin a)} {D : Data (Fin d)}
    {F : Data (Fin n)} {z : Fin n → Mark J} (hc : Admissible C) (hd : Admissible D)
    (h : Laws F) (lab : Labelled F z) (f : Embedding C F) (g : Embedding D F)
    (sides : Inherited f g) :
    ∃ k, ∃ (G : Data (Fin k)) (w : Fin k → Mark J), Admissible G ∧ Labelled G w ∧
      ∃ (u : Embedding C G) (v : Embedding D G) (r : Fin n ↪ Fin k),
        (∀ x, w (r x) = z x) ∧ (∀ x, u x = r (f x)) ∧ (∀ y, v y = r (g y)) ∧
        G.grade (last w) = F.grade (last z) ∧
        ∀ x ∈ last z, G.row (last w) (r x) = F.row (last z) x := by
  by_cases adm : Admissible F
  · exact ⟨n,F,z,adm,lab,f,g,Function.Embedding.refl _,fun _ => rfl,fun _ => rfl,
      fun _ => rfl,rfl,fun _ _ => rfl⟩
  have fc := f.le.lt_of_ne (fun e => adm (full_admitted hc f e))
  have gd := g.le.lt_of_ne (fun e => adm (full_admitted hd g e))
  have proper : ∀ m, m < n → ∀ q : Data (Fin m), Embedding q F → Admissible q := by
    intro m lt q i
    rcases sides i.range i.image_part (by simpa using lt) with sub | sub
    · obtain ⟨u,_⟩ := factorSide i f sub
      exact hc.of_embedding u
    · obtain ⟨u,_⟩ := factorSide i g sub
      exact hd.of_embedding u
  obtain ⟨Q,k,hq⟩ := complete step ⟨n,F,z,h,lab,proper⟩
  exact ⟨Q.n,Q.p,Q.l,hq,Q.lab,k.push f fc,k.push g gd,k.f,k.lab,fun _ => rfl,fun _ => rfl,
    k.finalGrade,k.finalRow⟩

theorem amalgamation (raw : RawUnion J) (lift : LiftLabels J) : Amalgamation J := by
  intro a c d A C D u v w ha _ hc hv hd hw i j hi hj
  rcases i.le.eq_or_lt with eq | ac
  · have onto := onto_of_eq i eq
    obtain ⟨r,hr⟩ := i.inverse onto ha.laws
    refine ⟨d,D,w,hd,hw,r.trans j,Embedding.refl _ hd.laws.whole,?_,fun _ => rfl,
      fun x => congrArg j.toEmbedding (hr x)⟩
    intro y
    obtain ⟨x,rfl⟩ := onto y
    change w (j (r (i x))) = v (i x)
    rw [hr,hj,hi]
  rcases j.le.eq_or_lt with eq | ad
  · have onto := onto_of_eq j eq
    obtain ⟨r,hr⟩ := j.inverse onto ha.laws
    refine ⟨c,C,v,hc,hv,Embedding.refl _ hc.laws.whole,r.trans i,fun _ => rfl,?_,
      fun x => congrArg i.toEmbedding (hr x).symm⟩
    intro y
    obtain ⟨x,rfl⟩ := onto y
    change v (i (r (j x))) = w (j x)
    rw [hr,hi,hj]
  let P : Stage J := ⟨c,C,v,hc.laws,hv,(admissible_iff.mp hc).2.1⟩
  obtain ⟨n,F,z,h,lab,f,g,sides,hf,hg,comm,_⟩ :=
    raw P hd hw ac ad i j (fun x => (hj x).trans (hi x).symm)
  obtain ⟨k,G,l,hk,hl,s,t,r,hr,hs,ht,_⟩ := finish (attach raw lift) hc hd h lab f g sides
  exact ⟨k,G,l,hk,hl,s,t,fun x => by rw [hs,hr,hf],
    fun x => by rw [ht,hr,hg],fun x => by rw [hs,ht,comm]⟩

theorem generic [Countable J] (raw : RawUnion J) (lift : LiftLabels J) :
    ∃ (s : System ℕ) (marks : ℕ → Mark J), Generic s marks :=
  exists_generic (amalgamation raw lift)

end Unsigned.Completion

end VCSimpler.FO
