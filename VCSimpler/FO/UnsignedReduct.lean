module

public import VCSimpler.FO.UnsignedBackAndForth
import VCSimpler.ThresholdChain

/-! # Initial segment reducts of generic unsigned systems -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels

open Finset UnsignedCode OrderMarkers
open scoped Classical

variable {X Y I J : Type} [DecidableEq X] [DecidableEq Y] [LinearOrder I] [LinearOrder J]
  {m n : ℕ} {p : Data (Fin n)} {A B : Finset (Fin n)}

namespace Reduct

private theorem mapChange (h : Laws p) (u : Fin m ↪ Fin n) (part : p.part (univ.map u))
    {D W : Finset (Fin m)}
    (red : Change (p.pullback u).part (p.pullback u).grade D W) :
    Change p.part p.grade (D.map u) (W.map u) := by
  refine ⟨map_subset_map.mpr red.1, fun C E hc he sub grade fixed => ?_⟩
  let F := univ.map u
  obtain ⟨U,_,hu⟩ := subset_map_iff.mp (show C ∩ F ⊆ univ.map u from inter_subset_right)
  obtain ⟨V,_,hv⟩ := subset_map_iff.mp (show E ∩ F ⊆ univ.map u from inter_subset_right)
  have a : (p.pullback u).part U := by
    change p.part (U.map u)
    rw [← hu]; exact h.inter hc part
  have b : (p.pullback u).part V := by
    change p.part (V.map u)
    rw [← hv]; exact h.inter he part
  have uv : U ⊆ V := map_subset_map.mp (by
    rw [← hu,← hv]; exact inter_subset_inter_right sub : U.map u ⊆ V.map u)
  have aux (T : Finset (Fin m)) (L : Finset (Fin n)) : T.map u ∩ (L ∩ F) = T.map u ∩ L := by
    rw [inter_comm L, ← inter_assoc, inter_eq_left.mpr (show T.map u ⊆ F from
      map_subset_map.mpr (subset_univ _))]
  have test := red.2 a b uv
  simp only [Data.pullback,map_inter,← hu,← hv,aux] at test
  have wu : W ∩ U = D ∩ U := map_injective u (by simp only [map_inter,← hu,aux,fixed])
  have wv := congrArg (Finset.map u) (test grade wu)
  simpa only [map_inter,← hv,aux] using wv

private theorem mapLegal (h : Laws p) (u : Fin m ↪ Fin n) (part : p.part (univ.map u))
    {D : Finset (Fin m)} {r : ℕ → Finset (Fin m)}
    (leg : Legal (p.pullback u).part (p.pullback u).grade (p.pullback u).cuts D r) :
    Legal p.part p.grade p.cuts (D.map u) (fun t => (r t).map u) := by
  refine ⟨fun t ht => by rw [leg.positive t ht], fun t => map_subset_map.mpr (leg.nested t),
    ?_,mapChange h u part leg.start, fun t ht => mapChange h u part (leg.step t ht)⟩
  rcases leg.cap with c | c
  · left
    intro t ht
    rw [c t ht]
    simp only [Data.cuts, Data.pullback,filter_map,Function.comp_def]
    rfl
  · exact .inr fun t ht => by rw [c t ht]

private theorem agreeCuts (h : Laws p) (part : p.part A)
    (eq : p.grade (B ∩ A) = p.grade B) (t : ℕ) :
    p.cuts B t ∩ A = p.cuts (B ∩ A) t := by
  ext x
  simp only [Data.cuts,mem_inter,mem_filter]
  by_cases hx : x ∈ B ∩ A
  · rw [h.agree B A part eq x hx]
    tauto
  · simp only [mem_inter] at hx
    tauto

/-- One round over an enumerated root. The first round can use a constant
cap. All subsequent rounds use equal starting grades. -/
theorem lift_round (adm : Admissible p) (u : Fin m ↪ Fin n) (part : p.part (univ.map u))
    {D : Finset (Fin m)} {r : Fin m → ℕ∞}
    (leg : Legal (p.pullback u).part (p.pullback u).grade (p.pullback u).cuts D (cut D r))
    (tr : B ∩ univ.map u = D.map u)
    (ready : p.grade (D.map u) = p.grade B ∨ ∀ x ∈ D, r x = ⊤) :
    ∃ v : Fin n → ℕ∞, Legal p.part p.grade p.cuts B (cut B v) ∧
      (∀ x ∈ B, 0 < v x) ∧ (∀ x ∈ D, v (u x) = r x) ∧
      p.grade (B.filter fun x => v x = ⊤) =
        p.grade ((B.filter fun x => v x = ⊤) ∩ univ.map u) := by
  let A := univ.map u
  let R := fun t => (cut D r t).map u
  have h := adm.laws
  have root : Legal p.part p.grade p.cuts (B ∩ A) R := by
    rw [show B ∩ A = _ from tr]
    exact mapLegal h u part leg
  have ex : ∃ s, ScheduleLift p.part p.grade p.cuts B A R s := by
    have zero := (p.grade_zero_iff B).mp
    have lifts := fun W (_ : W ⊆ B) => h.lifts W A part
    rcases ready with eq | high
    · have same : p.grade (B ∩ A) = p.grade B := by rw [show B ∩ A = _ from tr,eq]
      exact root.lift_of_grade_eq same zero (h.whole_legal B) lifts
        (fun t _ => agreeCuts h part same t)
    · have full (t) : R t = D.map u := by
        have e : cut D r t = D := filter_true_of_mem fun x hx => (high x hx).ge.trans' le_top
        unfold R
        rw [e]
      obtain ⟨s,hs,_⟩ := root.lift (h.mono B A part) zero (h.whole_legal B) lifts
        (c := fun _ => B) (.inr fun _ _ => rfl) (fun t _ => tr.trans (full t).symm)
      exact ⟨s,hs⟩
  obtain ⟨s,hs⟩ := ex
  let v := Tables.lastOffset 0 s
  have init := hs.legal.positive 0 (by decide)
  have hit (x) (hx : x ∈ B) (t : ℕ) : (t : ℕ∞) ≤ v x ↔ x ∈ s t := by
    have ant : Antitone s := fun _ _ le => hs.legal.subset le
    simpa [v] using Tables.le_lastOffset_iff (k := 0) (n := t) ant (show x ∈ s 0 by rwa [init])
  have cuts : cut B v = s := by
    funext t
    ext x
    rw [cut, Tables.mem_threshold]
    refine ⟨fun h => (hit x h.1 t).mp h.2, fun hx => ?_⟩
    have mem := hs.legal.subset (Nat.zero_le t) hx
    rw [init] at mem
    exact ⟨mem,(hit x mem t).mpr hx⟩
  refine ⟨v,by rw [cuts]; exact hs.legal,?_,?_,?_⟩
  · intro x hx
    have one := (hit x hx 1).mpr (by rwa [hs.legal.positive 1 le_rfl])
    exact lt_of_lt_of_le (by simp : (0 : ℕ∞) < ↑(1 : ℕ)) one
  · intro x hx
    have mem : u x ∈ B ∩ A := by rw [show B ∩ A = _ from tr]; exact (mem_map' u).mpr hx
    apply ENat.eq_of_forall_natCast_le_iff
    intro t
    rw [hit _ (mem_inter.mp mem).1]
    have e : u x ∈ s t ↔ u x ∈ s t ∩ A := by simp [ (mem_inter.mp mem).2 ]
    rw [e,hs.trace]
    simp [R,cut,hx]
  · obtain ⟨W,hw,_,eq⟩ := hs.survivors
    have e : B.filter (fun x => v x = ⊤) = W := by
      ext x
      rw [mem_filter,hw]
      constructor
      · rintro ⟨hx,top⟩ t
        exact (hit x hx t).mp (by rw [top]; exact le_top)
      · intro all
        have hx := all 0
        rw [init] at hx
        refine ⟨hx,ENat.eq_of_forall_natCast_le_iff fun t => iff_of_true
          ((hit x hx t).mpr (all t)) le_top⟩
    rw [e]
    exact eq

variable {l : Fin n → Mark J}

def free (l : Fin n → Mark J) := univ.filter fun x => l x = none

def Before (l : Fin n → Mark J) (j : J) := ∀ x i d, l x = some (i,d) → i < j

def fill (j : J) (v : ℕ∞) : Mark J :=
  if h : 0 < v.toNat then some (j,⟨v.toNat,h⟩) else none

theorem fill_cases (j : J) {v : ℕ∞} (pos : 0 < v) :
    (fill j v = none ↔ v = ⊤) ∧ time j (fill j v) = v := by
  cases v using ENat.recTopCoe with
  | top => simp [fill,time]
  | coe n =>
    have hn : 0 < n := by exact_mod_cast pos
    simp [fill,hn,time]

def add (l : Fin n → Mark J) (j : J) (v : Fin n → ℕ∞) (x : Fin n) : Mark J :=
  if l x = none then fill j (v x) else l x

private theorem at_earlier (i j : J) (lt : i < j) (v : Fin n → ℕ∞) (x : Fin n) :
    (present i (add l j v x) ↔ present i (l x)) ∧ time i (add l j v x) = time i (l x) := by
  by_cases hx : l x = none
  · simp only [add,hx,ite_true,fill]
    split <;> simp [present,time,lt.le,lt.ne']
  · simp [add,hx]

theorem before_add {i j : J} (lt : j < i) (prev : Before l j) (v : Fin n → ℕ∞) :
    Before (add l j v) i := by
  intro x k d e
  by_cases hx : l x = none
  · simp only [add,hx,ite_true,fill] at e
    split at e
    · cases e; exact lt
    · contradiction
  · rw [add,ite_eq_right hx] at e
    exact (prev x k d e).trans lt

theorem add_legal {j : J} {v : Fin n → ℕ∞} (h : Laws p) (leg : Labelled p l)
    (prev : Before l j) (pos : ∀ x ∈ free l, 0 < v x)
    (step : Legal p.part p.grade p.cuts (free l) (cut (free l) v)) :
    Labelled p (add l j v) := by
  intro i C hc
  rcases lt_trichotomy i j with lt | rfl | lt
  · have e : start (add l j v) i = start l i :=
      Set.ext fun x => (at_earlier i j lt v x).1
    have d : (fun x => time i (add l j v x)) = fun x => time i (l x) :=
      funext fun x => (at_earlier i j lt v x).2
    rw [e,d]
    exact leg i C hc
  · have e : trace (start (add l i v) i) C = free l ∩ C := by
      ext x
      simp only [mem_trace,start,Set.mem_ofPred_eq,mem_inter,free,mem_filter,mem_univ,true_and]
      cases hx : l x with
      | none =>
        simp only [add,hx,ite_true,fill]
        split <;> simp [present]
      | some z =>
        obtain ⟨k,d⟩ := z
        simp [add,hx,present,(prev x k d hx).not_ge]
    have eq : cut (free l ∩ C) (fun x => time i (add l i v x)) =
        fun t => cut (free l) v t ∩ C := by
      funext t
      ext x
      by_cases hx : x ∈ free l
      · have a := (mem_filter.mp hx).2
        simp [cut,hx,add,a,(fill_cases i (pos x hx)).2,and_comm]
      · simp [cut,hx]
    rw [e,eq]
    exact step.restrict h.inter hc (h.mono _ C hc) (h.legal _ C hc)
  · let D := trace (start (add l j v) i) C
    have full (k : ℕ) : cut D (fun x => time i (add l j v x)) k = D := by
      apply filter_true_of_mem
      intro x _
      change (k : ℕ∞) ≤ time i (add l j v x)
      cases e : add l j v x with
      | none => exact le_top
      | some z =>
        obtain ⟨a,b⟩ := z
        simp [time,(before_add lt prev v x a b e).ne]
    refine ⟨fun k _ => full k, ?_, Or.inr (fun k _ => full k), ?_, ?_⟩
    · intro k; rw [full,full]
    · rw [full]; exact Change.refl _
    · intro k _; rw [full,full]; exact Change.refl _

noncomputable def project (e : I ↪o J) : Mark J → Mark I
  | none => none
  | some (j,d) => if h : j ∈ Set.range e then some (h.choose,d) else none

@[simp] theorem project_hit (e : I ↪o J) (i : I) (d : ℕ+) :
    project e (some (e i,d)) = some (i,d) := by
  have h : e i ∈ Set.range e := ⟨i,rfl⟩
  rw [project,dite_eq_left h,e.injective h.choose_spec]

theorem project_add {e : I ↪o J} {j : J} (out : j ∉ Set.range e) (v : Fin n → ℕ∞)
    (x : Fin n) : project e (add l j v x) = project e (l x) := by
  by_cases hx : l x = none
  · simp only [add,hx,ite_true,fill]
    split <;> simp [project,out]
  · simp [add,hx]

def Pending (U : Finset J) (z w : Mark J) : Prop :=
  z = w ∨ (z = none ∧ ∃ k ∈ U, ∃ d, w = some (k,d))

private theorem pending_step {j : J} {U : Finset J} (lt : ∀ i ∈ U, j < i)
    {z w : Mark J} (pend : Pending (insert j U) z w)
    (old : ∀ i d, z = some (i,d) → i < j) :
    (z = none ↔ present j w) ∧
    Pending U (if z = none then fill j (time j w) else z) w := by
  rcases pend with rfl | ⟨rfl,k,hk,d,rfl⟩
  · rcases z with _ | ⟨i,d⟩
    · simp [Pending,present,time,fill]
    · simp [Pending,present,(old i d rfl).not_ge]
  · rcases mem_insert.mp hk with rfl | hk
    · simp [Pending,present,time,fill]; rfl
    · have l := lt k hk
      refine ⟨by simp [present,l.le],Or.inr ⟨?_,k,hk,d,rfl⟩⟩
      simp [fill,time,l.ne']

theorem lift_tail {e : I ↪o J} (adm : Admissible p) (u : Fin m ↪ Fin n)
    (part : p.part (univ.map u)) {a : Fin m → Mark J} (root : Labelled (p.pullback u) a)
    (U : Finset J) (tail : ∀ i ∈ U, i ∉ Set.range e)
    (leg : Labelled p l) (early : ∀ j ∈ U, Before l j)
    (pend : ∀ x, Pending U (l (u x)) (a x))
    (ready : p.grade (free l ∩ univ.map u) = p.grade (free l) ∨
      ∀ x j d, a x = some (j,d) → j ∈ U → ∃ i ∈ U, i < j) :
    ∃ L, Labelled p L ∧ (∀ x, L (u x) = a x) ∧ ∀ x, project e (L x) = project e (l x) := by
  induction U using Finset.induction_on_min generalizing l with
  | empty =>
    exact ⟨l,leg,fun x => by simpa [Pending] using pend x,fun _ => rfl⟩
  | insert j U lt ih =>
    have prev := early j (mem_insert_self _ _)
    have ps (x) := pending_step lt (pend x) (prev (u x))
    let D := trace (start a j) univ
    have tr : free l ∩ univ.map u = D.map u := by
      ext y
      rw [mem_inter]
      constructor
      · rintro ⟨hy,mem⟩
        obtain ⟨x,_,rfl⟩ := mem_map.mp mem
        exact (mem_map' u).mpr (mem_trace.mpr ⟨mem_univ _,(ps x).1.mp (mem_filter.mp hy).2⟩)
      · intro hy
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
        exact ⟨mem_filter.mpr ⟨mem_univ _,(ps x).1.mpr (mem_trace.mp hx).2⟩,
          (mem_map' u).mpr (mem_univ _)⟩
    have cap : p.grade (D.map u) = p.grade (free l) ∨ ∀ x ∈ D, time j (a x) = ⊤ := by
      rcases ready with eq | first
      · exact .inl (by rw [← tr,eq])
      right
      intro x _
      cases hx : a x with
      | none => rfl
      | some z =>
        obtain ⟨k,d⟩ := z
        have ne : k ≠ j := by
          rintro rfl
          obtain ⟨i,hi,less⟩ := first x k d hx (mem_insert_self _ _)
          rcases mem_insert.mp hi with rfl | hi
          · exact lt_irrefl _ less
          · exact (lt i hi).asymm less
        simp [time,ne]
    obtain ⟨v,step,pos,fix,grade⟩ := lift_round adm u part (root j univ part) tr cap
    have next : ∀ x, Pending U (add l j v (u x)) (a x) := by
      intro x
      unfold add
      by_cases h : l (u x) = none
      · have hx : x ∈ D := mem_trace.mpr ⟨mem_univ _,(ps x).1.mp h⟩
        rw [fix x hx]
        exact (ps x).2
      · simpa only [ite_eq_right h] using (ps x).2
    have eq : free (add l j v) = (free l).filter fun x => v x = ⊤ := by
      ext x
      simp only [free, mem_filter, mem_univ, true_and]
      by_cases hx : l x = none
      · have mem : x ∈ free l := mem_filter.mpr ⟨mem_univ _,hx⟩
        simp [add,hx,(fill_cases j (pos x mem)).1]
      · simp [add,hx]
    obtain ⟨L,hL,ha,proj⟩ := ih (fun i hi => tail i (mem_insert_of_mem hi))
      (add_legal adm.laws leg prev pos step) (fun i hi => before_add (lt i hi) prev v)
      next (.inl (by rw [eq]; exact grade.symm))
    exact ⟨L,hL,ha,fun x => (proj x).trans (project_add (tail j (mem_insert_self _ _)) v x)⟩

def push (e : I ↪o J) : Mark I → Mark J
  | none => none
  | some (i,d) => some (e i,d)

theorem push_legal (e : I ↪o J) {b : Fin n → Mark I} (leg : Labelled p b) :
    Labelled p (push e ∘ b) := by
  intro j C hc
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    have eq : start (push e ∘ b) (e i) = start b i := by
      ext x
      change present (e i) (push e (b x)) ↔ present i (b x)
      rcases b x with _ | ⟨k,d⟩ <;> simp [push,present]
    have tm : (fun x => time (e i) ((push e ∘ b) x)) = fun x => time i (b x) := by
      funext x
      simp only [Function.comp_apply]
      rcases b x with _ | ⟨k,d⟩ <;> simp [push,time]
    rw [eq,tm]
    exact leg i C hc
  · let D := trace (start (push e ∘ b) j) C
    have full (k : ℕ) : cut D (fun x => time j ((push e ∘ b) x)) k = D := by
      apply filter_true_of_mem
      intro x _
      change (k : ℕ∞) ≤ time j (push e (b x))
      rcases b x with _ | ⟨i,d⟩
      · exact le_top
      · simp [push,time,show e i ≠ j from fun eq => hj ⟨i,eq⟩]
    refine ⟨fun k _ => full k, ?_, Or.inr (fun k _ => full k), ?_, ?_⟩
    · intro k; rw [full,full]
    · rw [full]; exact Change.refl _
    · intro k _; rw [full,full]; exact Change.refl _

private theorem tail_set (e : I ↪o J) (lower : ∀ j ∉ Set.range e, ∃ i ∉ Set.range e, i < j)
    (a : Fin m → Mark J) :
    ∃ U : Finset J, (∀ i ∈ U, i ∉ Set.range e) ∧
      ∀ x j d, a x = some (j,d) → j ∉ Set.range e → j ∈ U ∧ ∃ i ∈ U, i < j := by
  have point (x : Fin m) : ∃ V : Finset J, (∀ i ∈ V, i ∉ Set.range e) ∧
      ∀ j d, a x = some (j,d) → j ∉ Set.range e → j ∈ V ∧ ∃ i ∈ V, i < j := by
    rcases a x with _ | ⟨j,d⟩
    · exact ⟨∅,by simp,by simp⟩
    by_cases h : j ∈ Set.range e
    · refine ⟨∅,by simp,?_⟩
      rintro _ _ eq; cases eq; exact fun bad => (bad h).elim
    obtain ⟨i,hi,lt⟩ := lower j h
    refine ⟨{j,i},by intro k hk; rcases mem_insert.mp hk with rfl | hk; exact h; rwa [mem_singleton.mp hk],?_⟩
    rintro _ _ eq _; cases eq
    exact ⟨by simp,i,by simp,lt⟩
  choose V hv using point
  refine ⟨univ.biUnion V,?_,?_⟩
  · intro i hi
    obtain ⟨x,_,mem⟩ := mem_biUnion.mp hi
    exact (hv x).1 i mem
  · intro x j d eq out
    obtain ⟨hj,i,hi,lt⟩ := (hv x).2 j d eq out
    exact ⟨mem_biUnion.mpr ⟨x,mem_univ _,hj⟩,i,mem_biUnion.mpr ⟨x,mem_univ _,hi⟩,lt⟩

/-- Restore the original root labels on a requested finite reduct extension. -/
theorem lift_extension {e : I ↪o J} (init : IsLowerSet (Set.range e))
    (lower : ∀ j ∉ Set.range e, ∃ i ∉ Set.range e, i < j)
    (adm : Admissible p) (u : Fin m ↪ Fin n) (part : p.part (univ.map u))
    {a : Fin m → Mark J} (root : Labelled (p.pullback u) a)
    {b : Fin n → Mark I} (leg : Labelled p b) (agree : ∀ x, project e (a x) = b (u x)) :
    ∃ L, Labelled p L ∧ (∀ x, L (u x) = a x) ∧ ∀ x, project e (L x) = b x := by
  obtain ⟨U,tail,all⟩ := tail_set e lower a
  have early : ∀ j ∈ U, Before (push e ∘ b) j := by
    intro j hj x k d eq
    simp only [Function.comp_apply] at eq
    rcases hx : b x with _ | ⟨i,c⟩
    · rw [hx] at eq; cases eq
    · rw [hx] at eq; change some (e i,c) = some (k,d) at eq
      cases eq
      exact lt_of_not_ge fun le => tail j hj (init le ⟨i,rfl⟩)
  have pend (x) : Pending U ((push e ∘ b) (u x)) (a x) := by
    rw [Function.comp_apply,← agree]
    cases hx : a x with
    | none => exact Or.inl rfl
    | some z =>
      obtain ⟨j,d⟩ := z
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hj
        rw [project_hit]; exact Or.inl rfl
      · exact Or.inr ⟨by simp [project,hj,push],j,(all x j d hx hj).1,d,rfl⟩
  obtain ⟨L,hL,ha,proj⟩ := lift_tail adm u part root U tail (push_legal e leg) early pend
    (Or.inr fun x j d eq hj => (all x j d eq (tail j hj)).2)
  refine ⟨L,hL,ha,fun x => (proj x).trans ?_⟩
  simp only [Function.comp_apply]
  rcases b x with _ | ⟨i,d⟩
  · rfl
  · exact project_hit e i d

end Reduct

open Reduct

variable {s : System X} {t : System Y} {a : X → Mark J} {e : I ↪o J}

omit [LinearOrder J] in
theorem Realizes.table_eq {q : Data (Fin m)} {b : Fin m → Mark J} {f : Fin m ↪ X}
    (h : Realizes s a q b f) : q = enumerate s.data f := by
  have part : q.part = (enumerate s.data f).part := funext fun B => propext (h.part B)
  have grade : q.grade = (enumerate s.data f).grade := funext fun B => (h.grade B).symm
  have row : q.row = (enumerate s.data f).row :=
    funext fun B => funext fun x => (h.row B x).symm
  generalize enumerate s.data f = r at part grade row ⊢
  cases q; cases r
  dsimp only at part grade row
  cases part; cases grade; cases row
  rfl

namespace Generic

variable (h : Generic s a)
include h

theorem reduct (init : IsLowerSet (Set.range e))
    (lower : ∀ j ∉ Set.range e, ∃ i ∉ Set.range e, i < j) :
    Generic s (project e ∘ a) := by
  constructor
  · intro i
    have eq (z : Mark J) : (present i (project e z) ↔ present (e i) z) ∧
        time i (project e z) = time (e i) z := by
      rcases z with _ | ⟨j,d⟩
      · exact ⟨Iff.rfl,rfl⟩
      by_cases hj : j ∈ Set.range e
      · obtain ⟨k,rfl⟩ := hj
        simp [present,time]
      · have lt : e i < j := lt_of_not_ge fun le => hj (init le ⟨i,rfl⟩)
        rw [project,dite_eq_right hj]
        simp [present,time,lt.le,lt.ne']
    have st : start (project e ∘ a) i = start a (e i) := Set.ext fun x => (eq (a x)).1
    have tm : (fun x => time i ((project e ∘ a) x)) = fun x => time (e i) (a x) :=
      funext fun x => (eq (a x)).2
    rw [st,tm]
    exact h.legal _
  · intro m n p l adm leg u part f root
    have lab : Labelled (p.pullback u) (a ∘ f) := by
      rw [root.table_eq]
      exact labelled_enum h.legal f
    obtain ⟨L,hL,fix,proj⟩ := lift_extension init lower adm u part lab leg root.label
    have old : Realizes s a (p.pullback u) (L ∘ u) f :=
      ⟨root.closed,root.part,root.grade,root.row,fun x => (fix x).symm⟩
    obtain ⟨g,hg,agree⟩ := h.extend adm hL u part f old
    exact ⟨g,⟨hg.closed,hg.part,hg.grade,hg.row,fun x =>
      (congrArg (project e) (hg.label x)).trans (proj x)⟩,agree⟩

theorem reduct_iff (init : IsLowerSet (Set.range e)) :
    Generic s (project e ∘ a) ↔ ¬ ∃ j, IsLeast (Set.range e)ᶜ j := by
  constructor
  · intro g
    have eq : remainder (project e ∘ a) ∅ = remainder a (Set.range e)ᶜ := by
      ext x
      simp only [remainder,Set.mem_ofPred_eq,Function.comp_apply]
      rcases a x with _ | ⟨j,d⟩
      · simp [project]
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hj
        simp
      · rw [project,dite_eq_right hj]
        simp only [Set.mem_compl_iff]
        simp [Set.mem_range] at hj
        simp [hj]
    have stop := (g.largeBlocks (T := ∅) fun _ hj => False.elim hj).stop
    rw [eq] at stop
    exact mt (h.active_iff_least init.compl).mpr stop
  · intro no
    apply h.reduct init
    intro j hj
    by_contra! bad
    exact no ⟨j,hj,fun i hi => bad i hi⟩

/-- The literal subtype version, including empty segments and empty tails. -/
theorem initial_segment_iff {S : Set J} (init : IsLowerSet S) :
    Generic s (project (OrderEmbedding.subtype (· ∈ S)) ∘ a) ↔
      ¬ ∃ j, IsLeast Sᶜ j := by
  have eq : Set.range (OrderEmbedding.subtype (· ∈ S)) = S := by
    ext j
    exact ⟨by rintro ⟨i,rfl⟩; exact i.property,fun hj => ⟨⟨j,hj⟩,rfl⟩⟩
  simpa only [eq] using h.reduct_iff (e := OrderEmbedding.subtype (· ∈ S)) (eq.symm ▸ init)

theorem wf_reduct (range : Set.range e = wfPart J) :
    Generic s (project e ∘ a) := by
  apply h.reduct
  · rw [range]
    intro i j le hj
    rcases le.eq_or_lt with rfl | lt
    · exact hj
    · exact wfPart_initial hj lt
  · rw [range]
    exact fun _ hj => exists_lower_tail hj

/-- Identify the well-founded segments in common coordinates, then
apply labelled back-and-forth to the two reducts. -/
theorem iso_of_w_eq [Countable X] [Countable Y] {b : Y → Mark I}
    (k : Generic t b) (eq : w J = w I) : Nonempty (Iso s t) := by
  let _ : WellFoundedLT (wfPart J) := wellFounded_wfPart J
  let _ : WellFoundedLT (wfPart I) := wellFounded_wfPart I
  unfold w at eq
  obtain ⟨r⟩ := Ordinal.type_eq.mp eq
  let f : wfPart J ↪o J := OrderEmbedding.subtype (· ∈ wfPart J)
  let g : wfPart J ↪o I :=
    { toFun := fun x => (r x).val
      inj' := fun _ _ e => r.injective (Subtype.ext e)
      map_rel_iff' := by
        intro x y
        change r x ≤ r y ↔ x ≤ y
        rw [← not_lt,← not_lt]
        exact not_congr r.map_rel_iff }
  have hf : Set.range f = wfPart J := by
    ext j
    exact ⟨by rintro ⟨x,rfl⟩; exact x.property,fun hj => ⟨⟨j,hj⟩,rfl⟩⟩
  have hg : Set.range g = wfPart I := by
    ext i
    refine ⟨?_,?_⟩
    · rintro ⟨x,rfl⟩
      exact (r x).property
    · intro hi
      obtain ⟨x,hx⟩ := r.surjective ⟨i,hi⟩
      exact ⟨x,congrArg Subtype.val hx⟩
  obtain ⟨iso,_⟩ := (k.wf_reduct hg).iso (h.wf_reduct hf)
  exact ⟨iso⟩

theorem iso_iff_w_eq [Countable X] [Countable Y] {b : Y → Mark I}
    (k : Generic t b) : Nonempty (Iso s t) ↔ w J = w I :=
  ⟨fun ⟨iso⟩ => h.w_eq_of_iso k iso, h.iso_of_w_eq k⟩

end Generic

end VCSimpler.FO.Unsigned.System.LinearLabels
