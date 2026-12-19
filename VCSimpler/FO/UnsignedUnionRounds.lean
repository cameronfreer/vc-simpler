module

public import VCSimpler.FO.UnsignedUnion
public import VCSimpler.FO.UnsignedGeneric

/-! # Occupied rounds and the prescribed final row of the raw union -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.Union

open Finset UnsignedCode VCSimpler.FO.Unsigned.System VCSimpler.FO.Unsigned.System.LinearLabels
open scoped Classical

variable {J : Type} [LinearOrder J] {n : ℕ}
  {p q F G : Data (Fin n)} {C D B A T : Finset (Fin n)} {l : Fin n → Mark J}

namespace Rounds

noncomputable def mask (l : Fin n → Mark J) (i : J) := trace (start l i) univ

def last (l : Fin n → Mark J) := univ.filter fun x => l x = none

noncomputable def times (l : Fin n → Mark J) (i : J) (x : Fin n) := time i (l x)

noncomputable def seq (l : Fin n → Mark J) (i : J) := cut (mask l i) (times l i)

theorem mask_inter (l : Fin n → Mark J) (i : J) (A : Finset (Fin n)) :
    mask l i ∩ A = trace (start l i) A := trace_nested _ (subset_univ _)

theorem seq_inter (l : Fin n → Mark J) (i : J) (A : Finset (Fin n)) (t : ℕ) :
    seq l i t ∩ A = cut (trace (start l i) A) (times l i) t := by
  rw [← mask_inter]
  ext x
  simp only [seq,cut,Tables.mem_threshold,mem_inter]
  tauto

theorem of_whole (laws : Laws F)
    (all : ∀ i, Legal F.part F.grade F.cuts (mask l i) (seq l i)) :
    Labelled F l := by
  intro i A a
  have test := (all i).restrict laws.inter a (laws.mono _ _ a) (laws.legal _ _ a)
  simp only [mask_inter,seq_inter] at test
  exact test

theorem seq_full (l : Fin n → Mark J) (i : J) (t : ℕ) (ht : t ≤ 1) :
    seq l i t = mask l i := by
  apply filter_true_of_mem
  intro x _
  change (t : ℕ∞) ≤ time i (l x)
  rcases l x with _ | ⟨j,d⟩
  · exact le_top
  · simp only [time]
    split
    · exact ENat.natCast_le_natCast.mpr (ht.trans d.property)
    · exact le_top

theorem anti (l : Fin n → Mark J) (i : J) : Antitone (seq l i) := by
  intro t u le x hx
  obtain ⟨mem,hit⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem,(ENat.natCast_le_natCast.mpr le).trans hit⟩

theorem last_subset (l : Fin n → Mark J) (i : J) (t : ℕ) : last l ⊆ seq l i t := by
  intro x hx
  have e := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨by simp [mask,start,e,present],by simp [times,e,time]⟩

def Early (F : Data (Fin n)) (l : Fin n → Mark J) (i : J) :=
  seq l i (F.grade (mask l i)) ≠ mask l i

theorem early_lt {i j : J} (h : Early F l i) (eq : mask l i = mask l j) : j ≤ i := by
  by_contra! lt
  apply h
  apply filter_true_of_mem
  intro x hx
  rw [eq] at hx
  have mem : present j (l x) := (mem_trace.mp hx).2
  change (_ : ℕ∞) ≤ time i (l x)
  cases e : l x with
  | none => exact le_top
  | some z =>
    obtain ⟨k,d⟩ := z
    rw [e] at mem
    simp [time,(lt.trans_le (show j ≤ k from mem)).ne']

theorem early_unique {i j : J} (hi : Early F l i) (hj : Early F l j)
    (eq : mask l i = mask l j) : i = j :=
  le_antisymm (early_lt hj eq.symm) (early_lt hi eq)

theorem reaches {r : ℕ → Finset (Fin n)} (h : Legal F.part F.grade F.cuts B r)
    {k : ℕ} (le : F.grade B ≤ k) : Change F.part F.grade B (r k) := by
  induction le with
  | refl => exact h.start
  | step le ih => exact ih.trans (h.step _ le)

/-- Legality in the two inherited blocks, expressed in union coordinates. -/
structure Both (F : Data (Fin n)) (C D : Finset (Fin n)) (l : Fin n → Mark J) : Prop where
  left : ∀ i, Legal F.part F.grade F.cuts (mask l i ∩ C) (fun t => seq l i t ∩ C)
  right : ∀ i, Legal F.part F.grade F.cuts (mask l i ∩ D) (fun t => seq l i t ∩ D)

variable (raw : Raw p q C D F) (ok : Both F C D l)

include raw in
theorem sides : Sides F C D := by
  have h := raw.laws
  refine ⟨raw.cover,raw.square.left,raw.square.right,h.empty,h.whole,h.single,h.inter,
    ?_,fun B _ => h.mono B,fun B _ => h.legal B,fun B _ => h.agree B,fun B _ => h.lifts B⟩
  simpa only [raw.cover] using raw.square.proper

include raw ok

theorem start_move (i : J) :
    Change F.part F.grade (mask l i) (seq l i (F.grade (mask l i))) := by
  apply (raw.square.change_iff (by rw [raw.cover]; exact subset_univ _) (filter_subset _ _)).mpr
  exact ⟨reaches (ok.left i) (raw.laws.mono _ _ raw.square.left),
    reaches (ok.right i) (raw.laws.mono _ _ raw.square.right)⟩

theorem step_move (i : J) (t : ℕ) (ht : F.grade (mask l i) ≤ t) :
    Change F.part F.grade (seq l i t) (seq l i (t+1)) := by
  apply (raw.square.change_iff (by rw [raw.cover]; exact subset_univ _)
    (anti l i (Nat.le_succ t))).mpr
  exact ⟨(ok.left i).step t ((raw.laws.mono _ _ raw.square.left).trans ht),
    (ok.right i).step t ((raw.laws.mono _ _ raw.square.right).trans ht)⟩

theorem forced {i : J} (early : Early F l i) (a : F.part A)
    (leg : Legal F.part F.grade F.cuts (mask l i ∩ A) (fun t => seq l i t ∩ A))
    (tie : F.grade (mask l i ∩ A) = F.grade (mask l i)) :
    ∀ t ≤ F.grade (mask l i), seq l i t ∩ A = F.cuts (mask l i ∩ A) t := by
  have low : seq l i (F.grade (mask l i ∩ A)) ∩ A ≠ mask l i ∩ A := by
    rw [tie]
    intro eq
    exact early ((start_move raw ok i).rigid a raw.laws.whole (subset_univ _)
      (subset_univ _) tie eq)
  exact fun t ht => leg.cap_of_low low t (tie.symm ▸ ht)

omit raw ok in
private theorem cap_exists (l : Fin n → Mark J) (i : J) (k : ℕ)
    (small : k = 0 → mask l i = ∅) :
    ∃ d : Fin n → ℕ, (∀ x ∈ mask l i, 0 < d x ∧ d x ≤ k) ∧
      (∀ x ∉ mask l i, d x = 0) ∧ ∀ t ≤ k, ((mask l i).filter fun x => t ≤ d x) = seq l i t := by
  let d (x : Fin n) := if x ∈ mask l i then (min (times l i x) (k : ℕ∞)).toNat else 0
  have cast (x) (hx : x ∈ mask l i) :
      (d x : ℕ∞) = min (times l i x) (k : ℕ∞) := by
    unfold d
    rw [ite_eq_left hx,ENat.natCast_toNat]
    exact (min_le_right _ _ |>.trans_lt (ENat.natCast_lt_top k)).ne
  have eq (t) (ht : t ≤ k) : ((mask l i).filter fun x => t ≤ d x) = seq l i t := by
    ext x
    rw [mem_filter,seq,cut,Tables.mem_threshold]
    refine and_congr_right fun hx => ?_
    rw [← ENat.natCast_le_natCast,cast x hx,le_min_iff]
    simp [ht]
  refine ⟨d,?_,fun x hx => ite_eq_right hx,eq⟩
  intro x hx
  have one : 1 ≤ k := Nat.pos_of_ne_zero fun e => by rw [small e] at hx; contradiction
  have mem : x ∈ (mask l i).filter (fun y => 1 ≤ d y) := by
    rwa [eq 1 one,seq_full l i 1 le_rfl]
  exact ⟨(mem_filter.mp mem).2, ENat.natCast_le_natCast.mp
    ((cast x hx).le.trans (min_le_right _ _))⟩

omit raw ok in
theorem choose_rows (F : Data (Fin n)) (l : Fin n → Mark J) :
    ∃ G : Data (Fin n), G.part = F.part ∧ G.grade = F.grade ∧
      (∀ i, Early F l i → ∀ t ≤ F.grade (mask l i), G.cuts (mask l i) t = seq l i t) ∧
      (∀ B, (¬ ∃ i, Early F l i ∧ mask l i = B) → G.cuts B = F.cuts B) := by
  have ex (B : Finset (Fin n)) :
      ∃ d : Fin n → ℕ, (∀ x ∈ B, 0 < d x ∧ d x ≤ F.grade B) ∧
        (∀ x ∉ B, d x = 0) ∧
        (∀ i, Early F l i → mask l i = B → ∀ t ≤ F.grade B,
          (B.filter fun x => t ≤ d x) = seq l i t) ∧
        ((¬ ∃ i, Early F l i ∧ mask l i = B) → d = F.row B) := by
    by_cases h : ∃ i, Early F l i ∧ mask l i = B
    · obtain ⟨i,hi,rfl⟩ := h
      obtain ⟨d,pos,out,eq⟩ := cap_exists l i _ (F.grade_zero_iff (mask l i)).mp
      refine ⟨d,pos,out,?_,fun no => (no ⟨i,hi,rfl⟩).elim⟩
      intro j hj same
      rw [early_unique hj hi same]
      exact eq
    · exact ⟨F.row B,fun _ hx => ⟨F.positive hx,F.le hx⟩,fun _ hx => F.outside hx,
        fun i hi eq => (h ⟨i,hi,eq⟩).elim,fun _ => rfl⟩
  choose d hd out eq old using ex
  let G : Data (Fin n) := { F with
    row := d
    positive := fun hx => (hd _ _ hx).1
    le := fun hx => (hd _ _ hx).2
    outside := fun hx => out _ _ hx }
  refine ⟨G,rfl,rfl,fun i hi => eq _ i hi rfl,?_⟩
  intro B no
  funext t
  change (B.filter fun x => t ≤ d B x) = _
  rw [old B no]
  rfl

private theorem fits (a : F.part A)
    (leg : ∀ i, Legal F.part F.grade F.cuts (mask l i ∩ A) (fun t => seq l i t ∩ A))
    (grades : G.grade = F.grade)
    (cap : ∀ i, Early F l i → ∀ t ≤ F.grade (mask l i), G.cuts (mask l i) t = seq l i t)
    (old : ∀ B, (¬ ∃ i, Early F l i ∧ mask l i = B) → G.cuts B = F.cuts B) (B) :
    Fits F (B ∩ A) (G.grade B) (fun t => G.cuts B t ∩ A) := by
  refine ⟨?_,fun t ht => by rw [cuts_high G _ ht,empty_inter],?_⟩
  · by_cases h : ∃ i, Early F l i ∧ mask l i = B
    · obtain ⟨i,hi,rfl⟩ := h
      have eq : (fun t => G.cuts (mask l i) t ∩ A) =
          fun t => if t ≤ F.grade (mask l i) then seq l i t ∩ A else ∅ := by
        funext t
        split
        · rename_i ht; rw [cap i hi t ht]
        · rename_i ht
          rw [cuts_high G _ (by rw [grades]; exact lt_of_not_ge ht),empty_inter]
      rw [eq]
      exact (leg i).truncate F.grade_zero_iff (raw.laws.mono _ _ a)
    · rw [old B h]; exact raw.laws.legal B A a
  · rw [grades]
    intro tie
    funext t
    by_cases h : ∃ i, Early F l i ∧ mask l i = B
    · obtain ⟨i,hi,rfl⟩ := h
      rcases le_or_gt t (F.grade (mask l i)) with le | gt
      · rw [cap i hi t le,forced raw ok hi a (leg i) tie t le]
      · rw [cuts_high G _ (by rwa [grades]),empty_inter,cuts_high F _ (by rwa [tie])]
    · rw [old B h]
      ext x
      simp only [Data.cuts,mem_filter,mem_inter]
      by_cases hx : x ∈ B ∩ A
      · rw [raw.laws.agree B A a tie x hx]; tauto
      · simp only [mem_inter] at hx; tauto

/-- The ordinary amalgam, including the final mask. Only crossing rows
with an early departure need to be replaced. -/
theorem ordinary :
    ∃ G, Raw p q C D G ∧ Labelled G l ∧ G.grade = F.grade ∧
      ∀ i, Early F l i → ∀ t ≤ F.grade (mask l i), G.cuts (mask l i) t = seq l i t := by
  obtain ⟨G,part,gr,cap,old⟩ := choose_rows F l
  have w : Rows F G C D := by
    refine ⟨part,?_,fits raw ok raw.square.left ok.left gr cap old,
      fits raw ok raw.square.right ok.right gr cap old⟩
    rw [gr]
    exact funext fun B => raw.square.grade B (by rw [raw.cover]; exact subset_univ _)
  have s := sides raw
  have keep {A} (side : A ⊆ C ∨ A ⊆ D) : SameOn F G A :=
    ⟨fun _ _ => by rw [part],fun _ _ => by rw [gr],fun _ sub x _ =>
      (w.row_eq s (side.imp (sub.trans ·) (sub.trans ·)) x).symm⟩
  have laws := w.laws s
  refine ⟨G,⟨laws,raw.cover,w.square s,raw.root,raw.left.trans (keep (.inl (Subset.refl _))),
    raw.right.trans (keep (.inr (Subset.refl _))),by rw [part]; exact raw.parts,
    by rw [gr]; exact raw.formula⟩,of_whole laws ?_,gr,cap⟩
  intro i
  refine ⟨seq_full l i,fun t => anti l i (Nat.le_succ t),?_,?_,?_⟩
  · rw [gr]
    by_cases early : Early F l i
    · exact Or.inl fun t ht => (cap i early t ht).symm
    · have full := not_not.mp early
      right
      intro t ht
      exact Finset.Subset.antisymm (filter_subset _ _) (full ▸ anti l i ht)
  · rw [part,gr]; exact start_move raw ok i
  · rw [part,gr]; exact step_move raw ok i

end Rounds

theorem SameOn.cuts (h : SameOn p F C) (sub : B ⊆ C) (t : ℕ) :
    p.cuts B t = F.cuts B t :=
  filter_congr fun x hx => by rw [h.row _ sub x hx]

/-- Numerical data outside the side are irrelevant. Intersect both
testing parts with the side before applying the old reduction test. -/
theorem SameOn.transfer (h : SameOn p F C) (cl : InterClosed F.part) (c : F.part C)
    (sub : B ⊆ C) {r : ℕ → Finset (Fin n)} (leg : Legal p.part p.grade p.cuts B r) :
    Legal F.part F.grade F.cuts B r := by
  have move {U V} (uc : U ⊆ C) (red : Change p.part p.grade U V) :
      Change F.part F.grade U V := by
    refine ⟨red.1,fun A E a e ae eq fix => ?_⟩
    have part (K) (hk : F.part K) := (h.part _ inter_subset_left).mpr (cl c hk)
    have test := red.2 (part A a) (part E e) (inter_subset_inter_left ae)
    simp only [← inter_assoc,inter_eq_left.mpr uc,inter_eq_left.mpr (red.1.trans uc)] at test
    rw [h.grade _ (inter_subset_left.trans uc),h.grade _ (inter_subset_left.trans uc)] at test
    exact test eq fix
  refine ⟨leg.positive,leg.nested,?_,?_,?_⟩
  · rw [← h.grade _ sub]
    simp only [← h.cuts sub]
    exact leg.cap
  · rw [← h.grade _ sub]
    exact move sub leg.start
  · intro t ht
    rw [← h.grade _ sub] at ht
    have le := leg.subset (Nat.zero_le t)
    rw [leg.positive 0 (by decide)] at le
    exact move (le.trans sub) (leg.step t ht)

open Rounds

def OnSide (p : Data (Fin n)) (C : Finset (Fin n)) (l : Fin n → Mark J) :=
  ∀ i, Legal p.part p.grade p.cuts (trace (start l i) C)
    (cut (trace (start l i) C) (times l i))

theorem Raw.both (h : Raw p q C D F) (left : OnSide p C l) (right : OnSide q D l) :
    Both F C D l := by
  constructor
  · intro i
    simp only [mask_inter,seq_inter]
    exact h.left.transfer h.laws.inter h.square.left (filter_subset _ _) (left i)
  · intro i
    simp only [mask_inter,seq_inter]
    exact h.right.transfer h.laws.inter h.square.right (filter_subset _ _) (right i)

/-- The actual numerical request on the right final trace, in the
coordinates of the original two tables. -/
structure Request (p q : Data (Fin n)) (C D T : Finset (Fin n)) (s : Fin n → ℕ) : Prop where
  high : q.grade (T ∩ D) < p.grade (T ∩ C)
  legal : Legal q.part q.grade q.cuts (T ∩ D) (fun t => (T ∩ D).filter fun x => t ≤ s x)
  bound : ∀ x ∈ T ∩ D, s x ≤ p.grade (T ∩ C)
  agree : ∀ x ∈ T ∩ (C ∩ D), s x = p.row (T ∩ C) x
  constant : (∀ x ∈ T ∩ C, p.row (T ∩ C) x = p.grade (T ∩ C)) →
    ∀ x ∈ T ∩ D, s x = p.grade (T ∩ C)

variable {s : Fin n → ℕ}

/-- Common conclusion for the two final-grade cases. -/
structure Joined (p q : Data (Fin n)) (C D : Finset (Fin n)) (l : Fin n → Mark J)
    (G : Data (Fin n)) : Prop where
  laws : Laws G
  labelled : Labelled G l
  left : SameOn p G C
  right : SameOn q G D
  parts : ∀ B, G.part B ↔ B = univ ∨ (B ⊆ C ∧ p.part B) ∨ (B ⊆ D ∧ q.part B)
  grade : G.grade (last l) = p.grade (last l ∩ C)
  row : ∀ x ∈ last l ∩ C, G.row (last l) x = p.row (last l ∩ C) x

/-- Apply case (a) directly to an ordinary labelled union. No assumption
on the sizes of the two sides or their final grades is needed beyond
the right grade being attained on the overlap. -/
theorem Raw.joined_a (h : Raw p q C D F) (lab : Labelled F l)
    (eq : q.grade (last l ∩ D) = p.grade (last l ∩ (C ∩ D))) :
    Joined p q C D l F := by
  have grade := h.case_a eq
  have tie := (h.left.grade _ inter_subset_right).symm.trans grade.symm
  refine ⟨h.laws,lab,h.left,h.right,h.parts,grade,fun x hx => ?_⟩
  exact (h.laws.agree _ C h.square.left tie x hx).trans
    (h.left.row _ inter_subset_right x hx).symm

theorem Raw.ordinary_a_of_both (h : Raw p q C D F) (both : Both F C D l)
    (eq : q.grade (last l ∩ D) = p.grade (last l ∩ (C ∩ D))) :
    ∃ G, Joined p q C D l G ∧ Raw p q C D G := by
  obtain ⟨G,g,lab,_,_⟩ := ordinary h both
  exact ⟨G,g.joined_a lab eq,g⟩

namespace Final

/-- One update changes the grade and row at the unlabelled mask only. -/
structure Update (F G : Data (Fin n)) (C D T : Finset (Fin n)) (s : Fin n → ℕ) : Prop where
  parts : G.part = F.part
  grades : G.grade = finalGrade F.grade C D T
  old : ∀ B, B ≠ T → G.row B = F.row B
  left : ∀ x ∈ T ∩ C, G.row T x = F.row (T ∩ C) x
  right : ∀ x ∈ T ∩ D, G.row T x = s x

variable (h : Raw p q C D F) (r : Request p q C D T s)
include h r

theorem high : F.grade (T ∩ D) < F.grade (T ∩ C) := by
  rw [← h.left.grade _ inter_subset_right,← h.right.grade _ inter_subset_right]
  exact r.high

theorem update : ∃ G, Update F G C D T s := by
  let v := fun x => if x ∈ T then (if x ∈ C then F.row (T ∩ C) x else s x) else 0
  have left (x) (hx : x ∈ T ∩ C) : v x = F.row (T ∩ C) x := by
    simp [v,(mem_inter.mp hx).1,(mem_inter.mp hx).2]
  have right (x) (hx : x ∈ T ∩ D) : v x = s x := by
    obtain ⟨xt,xd⟩ := mem_inter.mp hx
    by_cases xc : x ∈ C
    · have mem := mem_inter.mpr ⟨xt,xc⟩
      rw [left x mem,← h.left.row _ inter_subset_right x mem]
      exact (r.agree x (mem_inter.mpr ⟨xt,mem_inter.mpr ⟨xc,xd⟩⟩)).symm
    · simp [v,xt,xc]
  have bounds (x) (hx : x ∈ T) : 0 < v x ∧ v x ≤ F.grade (T ∩ C) := by
    have mem : x ∈ C ∪ D := by rw [h.cover]; exact mem_univ _
    rcases mem_union.mp mem with xc | xd
    · have a := mem_inter.mpr ⟨hx,xc⟩
      rw [left x a]
      exact ⟨F.positive a,F.le a⟩
    · have a := mem_inter.mpr ⟨hx,xd⟩
      rw [right x a,← h.left.grade _ inter_subset_right]
      have hit : x ∈ (T ∩ D).filter (fun y => 1 ≤ s y) := by
        have eq := r.legal.positive 1 le_rfl
        exact eq.symm ▸ a
      exact ⟨(mem_filter.mp hit).2,r.bound x a⟩
  let G : Data (Fin n) := {
    part := F.part
    grade := finalGrade F.grade C D T
    row := fun B => if B = T then v else F.row B
    empty := (h.square.final_eq_on_side T (.inl (empty_subset _))).trans F.empty
    bound := fun B => h.square.final_card T (by rw [h.cover]; exact subset_univ _) (F.bound _) (F.bound _)
    positive := by
      intro B x hx
      split
      · rename_i eq; subst B; exact (bounds x hx).1
      · exact F.positive hx
    le := by
      intro B x hx
      split
      · rename_i eq; subst B; rw [finalGrade_at (high h r)]; exact (bounds x hx).2
      · rename_i ne; rw [finalGrade,ite_eq_right ne]; exact F.le hx
    outside := by
      intro B x hx
      split
      · rename_i eq; subst B; simp [v,hx]
      · exact F.outside hx }
  refine ⟨G,rfl,rfl,fun B ne => ite_eq_right ne,?_,?_⟩
  · simpa only [G,ite_true] using left
  · simpa only [G,ite_true] using right

variable (u : Update F G C D T s)
include u

theorem inherited (side : A ⊆ C ∨ A ⊆ D) : SameOn F G A := by
  refine ⟨fun _ _ => by rw [u.parts],?_,?_⟩
  · intro B sub
    rw [u.grades,h.square.final_eq_on_side T (side.imp (sub.trans ·) (sub.trans ·))]
  · intro B sub x hx
    by_cases eq : B = T
    · subst B
      have tc : T ⊆ C := by
        rcases side with ac | ad
        · exact sub.trans ac
        · have gt := high h r
          rw [inter_eq_left.mpr (sub.trans ad)] at gt
          exact (gt.not_ge (h.laws.mono T C h.square.left)).elim
      have fix := u.left x (mem_inter.mpr ⟨hx,tc hx⟩)
      rw [inter_eq_left.mpr tc] at fix
      exact fix.symm
    · rw [u.old B eq]

omit h r in
theorem old_cuts (ne : B ≠ T) (k) : G.cuts B k = F.cuts B k := by
  simp only [Data.cuts,u.old B ne]

omit h r in
theorem left_cuts (k : ℕ) : G.cuts T k ∩ C = F.cuts (T ∩ C) k := by
  ext x
  simp only [Data.cuts,mem_inter,mem_filter]
  by_cases hx : x ∈ T ∩ C
  · rw [u.left x hx]; tauto
  · simp only [mem_inter] at hx; tauto

omit h r in
theorem right_cuts (k : ℕ) :
    G.cuts T k ∩ D = (T ∩ D).filter (fun x => k ≤ s x) := by
  ext x
  simp only [Data.cuts,mem_inter,mem_filter]
  by_cases hx : x ∈ T ∩ D
  · rw [u.right x hx]; tauto
  · simp only [mem_inter] at hx; tauto

theorem fits_side (B : Finset (Fin n)) (side : A = C ∨ A = D) :
    Fits F (B ∩ A) (G.grade B) (fun t => G.cuts B t ∩ A) := by
  have a : F.part A := side.elim (fun e => e.symm ▸ h.square.left)
    (fun e => e.symm ▸ h.square.right)
  have bound (t) (gt : G.grade B < t) : G.cuts B t ∩ A = ∅ := by
    rw [cuts_high G _ gt,empty_inter]
  by_cases eq : B = T
  · subst B
    rcases side with rfl | rfl
    · refine ⟨?_,bound,fun _ => funext (left_cuts u)⟩
      simp only [left_cuts u]
      exact h.laws.whole_legal _
    · refine ⟨?_,bound,?_⟩
      · simp only [right_cuts u]
        exact h.right.transfer h.laws.inter h.square.right inter_subset_right r.legal
      · rw [u.grades,finalGrade_at (high h r)]
        exact fun e => ((high h r).ne e).elim
  · refine ⟨?_,bound,?_⟩
    · simp only [old_cuts u eq]
      exact h.laws.legal B A a
    · rw [u.grades,finalGrade,ite_eq_right eq]
      intro tie
      funext t
      rw [old_cuts u eq]
      ext x
      simp only [Data.cuts,mem_inter,mem_filter]
      by_cases hx : x ∈ B ∩ A
      · rw [h.laws.agree B A a tie x hx]; tauto
      · simp only [mem_inter] at hx; tauto

omit r in
theorem side_bound (B : Finset (Fin n)) (side : A = C ∨ A = D) :
    F.grade (B ∩ A) ≤ G.grade B := by
  rw [u.grades]
  have le := (h.square.final_bounds T (B := B) (by rw [h.cover]; exact subset_univ _)).1
  rcases side with rfl | rfl
  · exact (le_max_left _ _).trans le
  · exact (le_max_right _ _).trans le

theorem inner {E : Finset (Fin n)} (B : Finset (Fin n)) (a : F.part A)
    (ae : A ⊆ E) (side : E = C ∨ E = D) :
    Legal G.part G.grade G.cuts (B ∩ A) (fun t => G.cuts B t ∩ A) ∧
    (G.grade (B ∩ A) = G.grade B → ∀ x ∈ B ∩ A, G.row B x = G.row (B ∩ A) x) := by
  have fits := fits_side h r u B side
  have sub : A ⊆ C ∨ A ⊆ D := by
    rcases side with rfl | rfl
    · exact Or.inl ae
    · exact Or.inr ae
  have same := inherited h r u sub
  have le := h.laws.mono (B ∩ E) A a
  constructor
  · have leg := fits.legal.restrict h.laws.inter a le (h.laws.legal _ _ a)
    simp only [inter_assoc,inter_eq_right.mpr ae] at leg
    exact same.transfer (by rw [u.parts]; exact h.laws.inter) (by rwa [u.parts])
      inter_subset_right leg
  · intro eq x hx
    rw [← same.grade _ inter_subset_right] at eq
    have top : F.grade (B ∩ E ∩ A) = G.grade B := by
      rw [inter_assoc,inter_eq_right.mpr ae,eq]
    have tie := le_antisymm (side_bound h u B side) (top.ge.trans le)
    have xe := mem_inter.mpr ⟨(mem_inter.mp hx).1,ae (mem_inter.mp hx).2⟩
    have pair (k : ℕ) : k ≤ G.row B x ↔ k ≤ F.row (B ∩ E) x := by
      have cut := congrFun (fits.tie tie) k
      simpa [Data.cuts,(mem_inter.mp xe).1,(mem_inter.mp xe).2] using
        congrArg (fun S => x ∈ S) cut
    have row := h.laws.agree _ _ a (top.trans tie.symm) x
      (mem_inter.mpr ⟨xe,(mem_inter.mp hx).2⟩)
    rw [inter_assoc,inter_eq_right.mpr ae] at row
    exact (le_antisymm ((pair _).mp le_rfl) ((pair _).mpr le_rfl)).trans
      (row.trans (same.row _ inter_subset_right x hx))

theorem keep (fix : G.cuts T (G.grade T) ∩ C = T ∩ C) :
    G.cuts T (G.grade T) = T := by
  have full (x) (hx : x ∈ T ∩ C) : p.row (T ∩ C) x = p.grade (T ∩ C) := by
    have mem := (mem_inter.mp (fix.symm ▸ hx : x ∈ G.cuts T (G.grade T) ∩ C)).1
    have le : G.grade T ≤ G.row T x := (mem_filter.mp mem).2
    rw [u.grades,finalGrade_at (high h r),u.left x hx] at le
    rw [h.left.row _ inter_subset_right x hx,h.left.grade _ inter_subset_right]
    exact le_antisymm (F.le hx) le
  apply filter_true_of_mem
  intro x hx
  have mem : x ∈ C ∪ D := by rw [h.cover]; exact mem_univ _
  rcases mem_union.mp mem with xc | xd
  · have hit : x ∈ G.cuts T (G.grade T) ∩ C := by rw [fix]; exact mem_inter.mpr ⟨hx,xc⟩
    exact (mem_filter.mp (mem_inter.mp hit).1).2
  · have hit := mem_inter.mpr ⟨hx,xd⟩
    change G.grade T ≤ G.row T x
    rw [u.grades,finalGrade_at (high h r),u.right x hit,r.constant full x hit,
      h.left.grade _ inter_subset_right]

theorem whole (B : Finset (Fin n)) : Legal G.part G.grade G.cuts B (G.cuts B) := by
  refine ⟨fun _ ht => G.cuts_low B ht,G.cuts_nested B,.inl (fun _ _ => rfl),?_,?_⟩
  · have sub : B ⊆ C ∪ D := by rw [h.cover]; exact subset_univ _
    have move : Change F.part F.grade B (G.cuts B (G.grade B)) := by
      apply (h.square.change_iff sub (filter_subset _ _)).mpr
      exact ⟨Rounds.reaches (fits_side h r u B (.inl rfl)).legal (side_bound h u B (.inl rfl)),
        Rounds.reaches (fits_side h r u B (.inr rfl)).legal (side_bound h u B (.inr rfl))⟩
    have start : Change F.part (finalGrade F.grade C D T) B (G.cuts B (G.grade B)) := by
      apply (h.square.final_change_iff (by rw [h.cover]; exact h.laws.whole) sub (high h r)).mpr
      refine ⟨move,?_⟩
      rintro rfl
      exact keep h r u
    rw [u.parts]
    exact (show G.grade = _ from u.grades).symm ▸ start
  · intro t ht
    rw [cuts_high G B (Nat.lt_succ_of_le ht)]
    exact Change.empty G.grade_zero_iff _

theorem laws : Laws G := by
  have restriction (B A) (a : F.part A) :
      Legal G.part G.grade G.cuts (B ∩ A) (fun t => G.cuts B t ∩ A) ∧
      (G.grade (B ∩ A) = G.grade B → ∀ x ∈ B ∩ A, G.row B x = G.row (B ∩ A) x) := by
    rcases h.square.proper A a with rfl | ac | ad
    · rw [h.cover]
      simp only [inter_univ]
      exact ⟨whole h r u B,fun _ _ _ => trivial⟩
    · exact inner h r u B a ac (.inl rfl)
    · exact inner h r u B a ad (.inr rfl)
  refine ⟨by rw [u.parts]; exact h.laws.empty,by rw [u.parts]; exact h.laws.whole,
    by rw [u.parts]; exact h.laws.single,by rw [u.parts]; exact h.laws.inter,?_,?_,?_,?_⟩
  · intro B A a
    rw [u.parts] at a
    rw [u.grades]
    simpa only [inter_univ] using h.square.final_mono T B a h.laws.whole (subset_univ _)
  · intro B A a
    rw [u.parts] at a
    exact (restriction B A a).1
  · intro B A a
    rw [u.parts] at a
    exact (restriction B A a).2
  · rw [u.parts,u.grades]
    exact h.final_lifts r.high

theorem labelled (eq : T = last l) (lab : Labelled F l) : Labelled G l := by
  subst T
  apply of_whole (laws h r u)
  intro i
  have old : Legal F.part F.grade F.cuts (mask l i) (seq l i) := lab i univ h.laws.whole
  have move {U V} (red : Change F.part F.grade U V) (sub : last l ⊆ V) :
      Change G.part G.grade U V := by
    rw [u.parts,u.grades]
    apply (h.square.final_change_iff (by rw [h.cover]; exact h.laws.whole)
      (by rw [h.cover]; exact subset_univ _) (high h r)).mpr
    exact ⟨red,fun e _ => Finset.Subset.antisymm red.1 (e.symm ▸ sub)⟩
  by_cases same : mask l i = last l
  · have full (k) : seq l i k = mask l i :=
      Finset.Subset.antisymm (filter_subset _ _) (by rw [same]; exact last_subset l i k)
    refine ⟨old.positive,old.nested,Or.inr (fun t _ => full t),?_,?_⟩
    · rw [full]; exact Change.refl _
    · intro t _; rw [full,full]; exact Change.refl _
  · have gr : G.grade (mask l i) = F.grade (mask l i) := by
      rw [u.grades,finalGrade,ite_eq_right same]
    refine ⟨old.positive,old.nested,?_,?_,?_⟩
    · simp only [gr,old_cuts u same]
      exact old.cap
    · rw [gr]; exact move old.start (last_subset _ _ _)
    · rw [gr]; exact fun t ht => move (old.step t ht) (last_subset _ _ _)

end Final

/-- Case (b) first realizes all occupied rounds and then modifies the
unlabelled mask. The requested right row is realized pointwise. -/
theorem Raw.prescribed_b_of_both (h : Raw p q C D F) (both : Both F C D l)
    (req : Request p q C D (last l) s) :
    ∃ G, Joined p q C D l G ∧ (∀ x ∈ last l ∩ D, G.row (last l) x = s x) ∧
      G.grade = finalGrade F.grade C D (last l) := by
  obtain ⟨H,g,lab,gr,_⟩ := ordinary h both
  obtain ⟨G,u⟩ := Final.update g req
  refine ⟨G,⟨Final.laws g req u,Final.labelled g req u rfl lab,
    g.left.trans (Final.inherited g req u (.inl (Subset.refl _))),
    g.right.trans (Final.inherited g req u (.inr (Subset.refl _))),
    by rw [u.parts]; exact g.parts,?_,?_⟩,u.right,by rw [u.grades,gr]⟩
  · rw [u.grades,finalGrade_at (Final.high g req),g.left.grade _ inter_subset_right]
  · exact fun x hx => (u.left x hx).trans (g.left.row _ inter_subset_right x hx).symm

theorem Raw.ordinary_a (h : Raw p q C D F) (left : OnSide p C l) (right : OnSide q D l)
    (eq : q.grade (last l ∩ D) = p.grade (last l ∩ (C ∩ D))) :
    ∃ G, Joined p q C D l G ∧ Raw p q C D G :=
  h.ordinary_a_of_both (h.both left right) eq

theorem Raw.prescribed_b (h : Raw p q C D F) (left : OnSide p C l) (right : OnSide q D l)
    (req : Request p q C D (last l) s) :
    ∃ G, Joined p q C D l G ∧ (∀ x ∈ last l ∩ D, G.row (last l) x = s x) ∧
      G.grade = finalGrade F.grade C D (last l) :=
  h.prescribed_b_of_both (h.both left right) req

theorem Joined.right_row (h : Joined p q C D l G)
    (tie : q.grade (last l ∩ D) = p.grade (last l ∩ C))
    (x) (hx : x ∈ last l ∩ D) (part : q.part D) :
    G.row (last l) x = q.row (last l ∩ D) x := by
  have gr := (h.right.grade _ inter_subset_right).symm.trans (tie.trans h.grade.symm)
  have a := (h.right.part D (Subset.refl _)).mp part
  exact (h.laws.agree _ D a gr x hx).trans (h.right.row _ inter_subset_right x hx).symm

section Enumerations

variable {m d : ℕ} {f : Fin m ↪ Fin n} {g : Fin d ↪ Fin n}

/-- Lift the local reduction into the ambient table. Only intersections
with the range of the enumeration are tested. -/
private theorem enum_move (cl : InterClosed F.part) (part : F.part (univ.map f))
    {U V : Finset (Fin m)}
    (red : Change (enumerate F f).part (enumerate F f).grade U V) :
    Change F.part F.grade (U.map f) (V.map f) := by
  have tr (A) : ∃ K : Finset (Fin m), K.map f = univ.map f ∩ A ∧
      ∀ W : Finset (Fin m), (W ∩ K).map f = W.map f ∩ A := by
    obtain ⟨K,_,eq⟩ := subset_map_iff.mp
      (show univ.map f ∩ A ⊆ univ.map f from inter_subset_left)
    refine ⟨K,eq.symm,fun W => ?_⟩
    rw [map_inter,← eq,← inter_assoc,inter_eq_left.mpr (map_subset_map.mpr (subset_univ _))]
  refine ⟨map_subset_map.mpr red.1,fun A E a e sub eq fix => ?_⟩
  obtain ⟨K,hk,ak⟩ := tr A
  obtain ⟨L,hl,el⟩ := tr E
  have k : (enumerate F f).part K := by
    change F.part (K.map f); rw [hk]; exact cl part a
  have z : (enumerate F f).part L := by
    change F.part (L.map f); rw [hl]; exact cl part e
  have kl : K ⊆ L := map_subset_map.mp (by
    rw [hk,hl]; exact inter_subset_inter_left sub : K.map f ⊆ L.map f)
  have test := red.2 k z kl
  have vk : V ∩ K = U ∩ K := map_injective f (by rw [ak,ak,fix])
  have grade : (enumerate F f).grade (U ∩ K) = (enumerate F f).grade (U ∩ L) := by
    simp only [enumerate,ak,el,eq]
  rw [← el,← el,test grade vk]

theorem enum_legal (cl : InterClosed F.part) (part : F.part (univ.map f))
    {U : Finset (Fin m)} {r : ℕ → Finset (Fin m)}
    (leg : Legal (enumerate F f).part (enumerate F f).grade (enumerate F f).cuts U r) :
    Legal F.part F.grade F.cuts (U.map f) (fun t => (r t).map f) := by
  refine ⟨fun t ht => by rw [leg.positive t ht],fun t => map_subset_map.mpr (leg.nested t),
    ?_,enum_move cl part leg.start,fun t ht => enum_move cl part (leg.step t ht)⟩
  rcases leg.cap with c | c
  · left
    intro t ht
    rw [c t ht]
    simp only [Data.cuts,enumerate,filter_map,Function.comp_def]
    rfl
  · exact .inr fun t ht => by rw [c t ht]

theorem enum_side (laws : Laws F) (part : F.part (univ.map f))
    (lab : Labelled (enumerate F f) (l ∘ f)) : OnSide F (univ.map f) l := by
  intro i
  have leg := enum_legal laws.inter part (lab i univ part)
  have eq : (trace (start (l ∘ f) i) univ).map f = trace (start l i) (univ.map f) := by
    unfold trace
    rw [filter_map]
    exact congrArg (Finset.map f) (filter_congr fun _ _ => Iff.rfl)
  have cut_eq (B : Finset (Fin m)) (t : ℕ) :
      (cut B (fun x => time i ((l ∘ f) x)) t).map f = cut (B.map f) (times l i) t := by
    unfold cut Tables.threshold
    rw [filter_map]
    rfl
  simp only [cut_eq,eq] at leg
  exact leg

theorem Raw.both_of_enumerations (h : Raw p q (univ.map f) (univ.map g) F)
    (left : Labelled (enumerate p f) (l ∘ f)) (right : Labelled (enumerate q g) (l ∘ g)) :
    Both F (univ.map f) (univ.map g) l := by
  rw [h.left.enumerate_eq f rfl] at left
  rw [h.right.enumerate_eq g rfl] at right
  constructor
  · intro i
    simp only [mask_inter,seq_inter]
    exact enum_side h.laws h.square.left left i
  · intro i
    simp only [mask_inter,seq_inter]
    exact enum_side h.laws h.square.right right i

/-- Ordinary labelled union on fixed common coordinates. The source and
target enumerations are unchanged and all round names are preserved. -/
theorem labelled_union (f : Fin m ↪ Fin n) (g : Fin d ↪ Fin n)
    (lp : Admissible (enumerate p f)) (lq : Admissible (enumerate q g))
    (left : Labelled (enumerate p f) (l ∘ f)) (right : Labelled (enumerate q g) (l ∘ g))
    (cover : univ.map f ∪ univ.map g = univ)
    (root : p.part (univ.map f ∩ univ.map g))
    (same : SameOn p q (univ.map f ∩ univ.map g)) :
    ∃ G, Raw p q (univ.map f) (univ.map g) G ∧ Labelled G l ∧
      enumerate G f = enumerate p f ∧ enumerate G g = enumerate q g := by
  obtain ⟨_,h,_,_⟩ := of_admissible f g lp lq cover root same
  obtain ⟨G,r,lab,_,_⟩ := ordinary h (h.both_of_enumerations left right)
  exact ⟨G,r,lab,(r.left.enumerate_eq f rfl).symm,(r.right.enumerate_eq g rfl).symm⟩


private theorem Raw.rebase_right (h : Raw p q C D F) : Raw p F C D F := by
  refine ⟨h.laws,h.cover,h.square,h.root,h.left,
    ⟨fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,?_,?_⟩
  · intro B
    refine (h.parts B).trans (or_congr Iff.rfl (or_congr Iff.rfl ?_))
    exact and_congr_right fun sub => h.right.part B sub
  · intro B
    rw [← h.right.grade _ inter_subset_right]
    exact h.formula B

omit [LinearOrder J] in
theorem last_map (g : Fin d ↪ Fin n) (l : Fin n → Mark J) :
    (last (l ∘ g)).map g = last l ∩ univ.map g := by
  ext x
  rw [mem_inter]
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,(mem_map' g).mpr (mem_univ _)⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    exact (mem_map' g).mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)

/-- The prescription is checked using only the finite right-hand table.
The whole ordinary union has already been labelled. -/
theorem Raw.prescribed_enum (h : Raw p q C (univ.map g) F) (lab : Labelled F l)
    (gt : q.grade (last l ∩ univ.map g) < p.grade (last l ∩ C))
    (leg : Legal (enumerate q g).part (enumerate q g).grade (enumerate q g).cuts
      (last (l ∘ g)) (fun t => (last (l ∘ g)).filter fun x => t ≤ s (g x)))
    (bound : ∀ x ∈ last l ∩ univ.map g, s x ≤ p.grade (last l ∩ C))
    (agree : ∀ x ∈ last l ∩ (C ∩ univ.map g), s x = p.row (last l ∩ C) x)
    (constant : (∀ x ∈ last l ∩ C, p.row (last l ∩ C) x = p.grade (last l ∩ C)) →
      ∀ x ∈ last l ∩ univ.map g, s x = p.grade (last l ∩ C)) :
    ∃ G, Joined p q C (univ.map g) l G ∧ (∀ x ∈ last l ∩ univ.map g, G.row (last l) x = s x) ∧
      G.grade = finalGrade F.grade C (univ.map g) (last l) := by
  have req : Request p F C (univ.map g) (last l) s := by
    refine ⟨by rwa [← h.right.grade _ inter_subset_right],?_,bound,agree,constant⟩
    rw [h.right.enumerate_eq g rfl] at leg
    have test := enum_legal h.laws.inter h.square.right leg
    have eq (t : ℕ) :
        ((last (l ∘ g)).filter fun x => t ≤ s (g x)).map g =
        (last l ∩ univ.map g).filter fun x => t ≤ s x := by
      rw [← last_map,filter_map]
      rfl
    simp only [eq,last_map] at test
    exact test
  have base := h.rebase_right
  obtain ⟨G,u⟩ := Final.update base req
  refine ⟨G,⟨Final.laws base req u,Final.labelled base req u rfl lab,
    h.left.trans (Final.inherited base req u (.inl (Subset.refl _))),
    h.right.trans (Final.inherited base req u (.inr (Subset.refl _))),
    by rw [u.parts]; exact h.parts,?_,?_⟩,u.right,u.grades⟩
  · rw [u.grades,finalGrade_at (Final.high base req),h.left.grade _ inter_subset_right]
  · exact fun x hx => (u.left x hx).trans (h.left.row _ inter_subset_right x hx).symm

end Enumerations

end VCSimpler.FO.Unsigned.Union
