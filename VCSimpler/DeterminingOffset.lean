module

public import VCSimpler.Census
public import VCSimpler.RankSpectrum
public import VCSimpler.BoundedLists
public import VCSimpler.PairStep

/-! # Exact infinite ranks of positive determining receivers

At one move beyond the stage, a closed tuple sees both determination
and the limiting offsets at its surviving points. These data let us
amalgamate two copies of a determining cover over the tuple, keeping
both copies minimal in the amalgam.
-/

@[expose] public section

namespace VCSimpler.Chart

variable {a n : ℕ} {ξ : Ordinal.{0}} {A : Chart (Fin a) ξ}
  {C : Chart (Fin n) ξ} {f g : Fin a ↪ Fin n}

/-- Two free inclusions into a flat chart can be joined over a single
uniform point extension of their common root. -/
private theorem flat_span (hf : A.Embeds C f) (hg : A.Embeds C g)
    (nf : ¬ C.Fixed f) (ng : ¬ C.Fixed g) (flat : C.Flat) (pos : 0 < C.topGrade) :
    ∃ (k : ℕ) (G : Chart (Fin k) ξ) (l r : Fin n ↪ Fin k),
      C.Embeds G l ∧ C.Embeds G r ∧ f.trans l = g.trans r ∧ G.Fixed l ∧ G.Fixed r := by
  have le : A.topGrade ≤ C.topGrade := by simpa only [atGrade_self] using hf.atGrade_le ξ
  obtain ⟨P,hp,_,grade,fp,np⟩ := uniform_extension A ⟨_,pos⟩ le
  obtain ⟨D,d⟩ := strip hf hp True
  obtain ⟨E,e⟩ := strip hg hp True
  obtain ⟨_,G,l,r,hl,hr,eq,_,left,right⟩ := span d.right e.right
  refine ⟨_,G,_,_,d.left.comp hl,e.left.comp hr,?_,?_,?_⟩
  · apply Function.Embedding.ext
    intro i
    have h := DFunLike.congr_fun eq (Fin.castAdd 1 i)
    simpa only [Function.Embedding.trans_apply, Fin.coe_castAddEmb, donor_left] using h
  · exact hl.fixed_comp.mpr ⟨left (e.right_min (.inr ⟨grade.ge,np,fp⟩)),
      d.left_min (.inr ⟨trivial,grade.le,nf,flat⟩)⟩
  · exact hr.fixed_comp.mpr ⟨right (d.right_min (.inr ⟨grade.ge,np,fp⟩)),
      e.left_min (.inr ⟨trivial,grade.le,ng,flat⟩)⟩

/-- In a nonflat chart a low point forces both copies to stay minimal
after adjoining the top row as one more block and projecting back. -/
private theorem nonflat_span (hf : A.Embeds C f) (hg : A.Embeds C g)
    (low : ¬ C.Flat) (agree : ∀ i ∈ finalTop A.label,
      C.tables.row (finalTop C.label) (f i) = C.tables.row (finalTop C.label) (g i)) :
    ∃ (k : ℕ) (G : Chart (Fin k) ξ) (l r : Fin n ↪ Fin k),
      C.Embeds G l ∧ C.Embeds G r ∧ f.trans l = g.trans r ∧ G.Fixed l ∧ G.Fixed r := by
  unfold Flat at low
  push Not at low
  obtain ⟨x,hx,ne⟩ := low
  let v (i) := (C.tables.row (finalTop C.label) i : ℕ∞)
  have law : C.tables.Lawful (finalTop C.label) v :=
    Tables.permitted_lawful C.legal (Or.inl fun _ _ => rfl)
  let D := C.appendBlock law
  let B := A.appendBlock hf.restrict_top_row
  have h : B.Embeds D f := ⟨hf.closed,hf.order,hf.row,fun i => by
    change (A.label i).or _ = (C.label (f i)).or _
    rw [hf.label]⟩
  have t : B.Embeds D g := ⟨hg.closed,hg.order,hg.row,fun i => by
    change (A.label i).or (Stamp.depart ξ (v (f i))) =
      (C.label (g i)).or (Stamp.depart ξ (v (g i)))
    rw [← hg.label]
    by_cases hi : A.label i = none
    · rw [show v (f i) = v (g i) from congrArg Nat.cast (agree i (mem_finalTop.mpr hi))]
    · obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp hi
      rw [hw,Option.some_or,Option.some_or]⟩
  have pr : D.project ξ (Order.le_succ ξ) = C := C.project_appendBlock law
  have start : startingMask D.label ξ = finalTop C.label := by
    rw [← D.top_after_projection (Order.le_succ ξ),pr]
  have small : (D.label x).offset ξ < D.atGrade ξ := by
    unfold atGrade
    rw [start]
    exact (C.append_offset law hx).trans_lt
      (ENat.natCast_lt_natCast.mpr (lt_of_le_of_ne (C.tables.row_le_grade hx) ne))
  obtain ⟨_,G,l,r,hl,hr,eq,grade,_,_⟩ := span h t
  have full : G.atGrade ξ = D.atGrade ξ := (grade ξ).trans (max_self _)
  refine ⟨_,G.project ξ (Order.le_succ ξ),l,r,pr ▸ hl.project_embeds (Order.le_succ ξ),
    pr ▸ hr.project_embeds (Order.le_succ ξ),eq,?_,?_⟩
  · unfold Fixed
    rw [G.top_after_projection]
    exact hl.minimal_start_of_low full (start ▸ hx) small
  · unfold Fixed
    rw [G.top_after_projection]
    exact hr.minimal_start_of_low full (start ▸ hx) small

end VCSimpler.Chart

namespace VCSimpler.Reading

open TauCeti Ordinal Coding Chart Context

universe u

variable {M : Type u} [chartLanguage.Structure M]
  {ξ : Ordinal.{0}} {l : M → Stamp} {n : ℕ} {xs ys : Fin n → M}

/-- A single extra move detects the limiting offset at each active entry. -/
theorem limiting_of_depth_succ (r : Receiver ξ l)
    (bf : BFEquiv (L := chartLanguage) (ξ + 1) n xs ys)
    (i : Fin n) (hx : l (xs i) = none) :
    limiting ξ l (xs i) = limiting ξ l (ys i) := by
  obtain ⟨old,forth,back⟩ := (BFEquiv.add_one ξ xs ys).mp bf
  have hy := (stamps_of_depth ξ r r old i).symm.trans hx
  apply ENat.eq_of_forall_natCast_le_iff
  intro t
  rw [← probe_iff_limiting r hx,← probe_iff_limiting r hy]
  constructor
  · apply Probe.transfer i
    intro x
    obtain ⟨y,h⟩ := forth x
    refine ⟨y,BFEquiv.zero.mp (h.mono bot_le),?_⟩
    simpa using stamps_of_depth ξ r r h (Fin.last n)
  · apply Probe.transfer i
    intro y
    obtain ⟨x,h⟩ := back y
    refine ⟨x,BFEquiv.zero.mp (h.symm.mono bot_le),?_⟩
    simpa using stamps_of_depth ξ r r h.symm (Fin.last n)

private theorem free_in_cover (r : Receiver ξ l) {P C : Context ξ l} (pc : P ≤ C)
    (det : Determines l (Set.range C.point) ξ) (free : ¬ Determines l (Set.range P.point) ξ) :
    ¬ C.chart.Fixed ⟨inclusion pc,(chart_fits r.1 pc).1⟩ := by
  intro fix
  apply free
  refine (determines_factor r.1 pc).mpr ⟨det,?_⟩
  unfold Context.Minimal
  rw [indices_inclusion r.1 pc]
  simpa only [Fixed,carrier,Finset.map_eq_image] using! fix

/-- A closed tuple in a receiver with a positive determining chart
has its full orbit determined by one more move, even at a finite stage. -/
theorem determining_closed_orbit (r : Receiver ξ l) {S : Context ξ l}
    (det : Determines l (Set.range S.point) ξ) (pos : 0 < S.topGrade)
    {A : Chart (Fin n) ξ} (src : Occurs l A xs)
    (bf : BFEquiv (L := chartLanguage) (ξ + 1) n xs ys) :
    ∀ α : Ordinal.{0}, BFEquiv (L := chartLanguage) α n xs ys := by
  have dst := (depth_iff r r src).mp (bf.mono le_self_add)
  by_cases dx : Determines l (Set.range xs) ξ
  · have dy := transfer_one r r src bf dx
    exact (compare_exact_above r.1 r.1 (exact_above_determining r dx)
      (exact_above_determining r dy) A xs ys src dst (Set.Subset.refl _) (Set.Subset.refl _)).2
  have dy : ¬ Determines l (Set.range ys) ξ := fun h => dx (transfer_one r r dst bf.symm h)
  let P : Context ξ l := ⟨_,A,xs,src⟩
  let Q : Context ξ l := ⟨_,A,ys,dst⟩
  let := directed r.1
  obtain ⟨R,pr,qr⟩ := exists_ge_ge P Q
  obtain ⟨C,sc,rc⟩ := exists_ge_ge S R
  have pc := pr.trans rc
  have qc := qr.trans rc
  have dc := det.larger (show Set.range S.point ⊆ Set.range C.point from sc)
  let f : Fin n ↪ Fin C.size := ⟨inclusion pc,(chart_fits r.1 pc).1⟩
  let g : Fin n ↪ Fin C.size := ⟨inclusion qc,(chart_fits r.1 qc).1⟩
  have hf : A.Embeds C.chart f := chart_embeds r.1 pc
  have hg : A.Embeds C.chart g := chart_embeds r.1 qc
  have join : ∃ (k : ℕ) (G : Chart (Fin k) ξ) (u v : Fin C.size ↪ Fin k),
      C.chart.Embeds G u ∧ C.chart.Embeds G v ∧ f.trans u = g.trans v ∧ G.Fixed u ∧ G.Fixed v := by
    by_cases flat : C.chart.Flat
    · exact flat_span hf hg (free_in_cover r pc dc dx) (free_in_cover r qc dc dy)
        flat (pos.trans_le (grade_mono r.1 sc))
    apply nonflat_span hf hg flat
    intro i hi
    have x : f i ∈ finalTop C.chart.label :=
      mem_finalTop.mpr ((hf.label i).symm.trans (mem_finalTop.mp hi))
    have y : g i ∈ finalTop C.chart.label :=
      mem_finalTop.mpr ((hg.label i).symm.trans (mem_finalTop.mp hi))
    apply ENat.natCast_inj.mp
    rw [← C.limiting_fixed r.1 dc _ x,← C.limiting_fixed r.1 dc _ y,
      show C.point (f i) = xs i from point_inclusion pc i,
      show C.point (g i) = ys i from point_inclusion qc i]
    exact limiting_of_depth_succ r bf i ((src.2 i).trans (mem_finalTop.mp hi))
  obtain ⟨_,G,u,v,hu,hv,eq,mu,mv⟩ := join
  obtain ⟨as,oa,ea⟩ := r.one.extend r.1 hu (fun _ => mu) le_top C.occurs
  obtain ⟨bs,ob,eb⟩ := r.one.extend r.1 hv (fun _ => mv) le_top C.occurs
  have above := exact_above_determining r dc
  have both := (compare_exact_above r.1 r.1 above above G as bs oa ob
    (ea ▸ Set.range_comp_subset_range u as) (eb ▸ Set.range_comp_subset_range v bs)).2
  have left : as ∘ (f.trans u) = xs :=
    (congrArg (· ∘ f) ea).trans (funext (point_inclusion pc))
  have right : bs ∘ (f.trans u) = ys := by
    rw [eq]
    exact (congrArg (· ∘ g) eb).trans (funext (point_inclusion qc))
  intro α
  rw [← left,← right]
  exact (both α).comp _

/-- At an infinite stage the generated cover of a tuple costs no moves.
Consequently the same single extra move works for arbitrary tuples. -/
theorem determining_orbit (inf : ω ≤ ξ) (r : Receiver ξ l) {S : Context ξ l}
    (det : Determines l (Set.range S.point) ξ) (pos : 0 < S.topGrade)
    (bf : BFEquiv (L := chartLanguage) (ξ + 1) n xs ys) :
    ∀ α : Ordinal.{0}, BFEquiv (L := chartLanguage) α n xs ys := by
  obtain ⟨m,D,zs,f,hz,eq,gen⟩ := generated_cover r.1 xs
  rw [← eq] at bf
  obtain ⟨ws,h,he⟩ := extend_generated r.1 gen hz (inf.trans le_self_add) bf
  have src : Occurs l (r.1.namedChart D zs hz) zs := ⟨hz,fun _ => rfl⟩
  intro α
  rw [← eq,← he]
  exact (determining_closed_orbit r det pos src h α).comp f

end VCSimpler.Reading

namespace VCSimpler.Scott

open TauCeti Ordinal Reading Reading.Context

universe u

variable {M : Type u} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
  {j : ℕ} {b : Bool}

/-- At infinite height a positive determining record costs exactly one move,
independently of its grade and flatness. -/
theorem rank_of_determining (inf : ω ≤ ξ) (r : Receiver ξ l)
    (h : Records ξ l (.inl (j,b))) : processRank M = Ordinal.lift.{u} (ξ + 1) := by
  apply le_antisymm
  · obtain ⟨pos,S,det,grade,_⟩ := h
    apply (process_le _).mpr
    rw [selfStabilizesCompletely_def]
    intro n a c
    exact ⟨fun bf => determining_orbit inf r det (grade ▸ pos) bf _,
      fun bf => bf.mono le_self_add⟩
  rw [lift_add_one]
  apply Order.add_one_le_iff.mpr
  refine lt_of_le_of_ne (reached_le_rank r) fun eq => ?_
  have gen := (rank_at_infinite inf r).mp eq.symm
  exact Sum.inl_ne_inr (h.unique r (t' := .inr (gradeBound ξ l)) ⟨rfl,gen⟩)

/-- Both rank conventions for every positive determining record, including
the finite-height case where the two ranks are both ω. -/
theorem ranks_of_determining (r : Receiver ξ l) (h : Records ξ l (.inl (j,b))) :
    processRank M = Ordinal.lift.{u} (max ω (ξ + 1)) ∧
    internalRank M = Ordinal.lift.{u} (max ω (ξ + 1 + 1)) := by
  let X : Model.{u} := ⟨M,inferInstance,by
    apply receiver_zero_iff.mp
    have z : (fun x => (l x).project 0) = fun _ => none := by
      funext x
      rcases l x with _ | ⟨β,d⟩ <;> simp [Stamp.project]
    exact z ▸ receiver_project r (show 0 ≤ ξ from bot_le)⟩
  rcases lt_or_ge ξ ω with fin | inf
  · have one : ξ + 1 < ω := isSuccLimit_omega0.succ_lt fin
    have two : ξ + 1 + 1 < ω := isSuccLimit_omega0.succ_lt one
    rw [max_eq_left one.le,max_eq_left two.le]
    have s : internalRank M = Ordinal.lift.{u} (ω : Ordinal.{0}) :=
      internal_of_finite_height (X := X) r (h.terminal r) fin
    refine ⟨le_antisymm (selfStabilizationOrdinal_le_internalScottRank.trans_eq s) ?_,s⟩
    rw [lift_omega0]
    exact omega_le_process X
  · have one : ω ≤ ξ + 1 := inf.trans le_self_add
    rw [max_eq_right one,max_eq_right (one.trans le_self_add)]
    have rank := rank_of_determining inf r h
    exact ⟨rank,internal_of_successor ξ X rank⟩

open scoped Classical in
/-- The other terminal case. At a limit the supremum of tuple ranks
is unattained precisely when deletion has exhausted the model. -/
theorem ranks_of_generic {X : Model.{u}} {l : X.carrier → Stamp} {K : ℕ∞}
    (r : Receiver ξ l) (h : Records ξ l (.inr K)) :
    AtRank (max ω ξ) X ∧
    AtInternal (max ω (if Order.IsSuccLimit ξ ∧ K = 0 then ξ else ξ + 1)) X := by
  rcases lt_or_ge ξ ω with fin | inf
  · have small := isSuccLimit_omega0.succ_lt fin
    have s := internal_of_finite_height (X := X) r (h.terminal r) fin
    have le : (if Order.IsSuccLimit ξ ∧ K = 0 then ξ else ξ + 1) ≤ ω := by
      split
      · exact fin.le
      · exact small.le
    rw [max_eq_left fin.le,max_eq_left le]
    refine ⟨le_antisymm (selfStabilizationOrdinal_le_internalScottRank.trans_eq s) ?_,s⟩
    rw [lift_omega0]
    exact omega_le_process X
  have rank : AtRank ξ X := (rank_at_infinite inf r).mpr (h.1.symm ▸ h.2)
  rw [max_eq_right inf]
  refine ⟨rank,?_⟩
  split
  · rename_i pos
    obtain ⟨lim,zero⟩ := pos
    rw [max_eq_right inf]
    exact (internal_iff_grade_zero lim r).mpr (h.1.trans zero)
  rename_i nonzero
  rw [max_eq_right (inf.trans le_self_add)]
  rcases zero_or_succ_or_isSuccLimit ξ with rfl | ⟨δ,rfl⟩ | lim
  · exact (omega0_pos.not_ge inf).elim
  · rw [Order.succ_eq_add_one] at rank ⊢
    exact internal_of_successor δ X rank
  exact ((process_iff_internal_limit lim X).mp rank).resolve_left
    (fun eq => nonzero ⟨lim,h.1.symm.trans ((internal_iff_grade_zero lim r).mp eq)⟩)

end VCSimpler.Scott
