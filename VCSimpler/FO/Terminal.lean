module

public import VCSimpler.FO.Height
public import VCSimpler.LimitingOffset
public import VCSimpler.Append

/-! # Terminal alternatives for systems of admitted blocks -/

@[expose] public section

namespace VCSimpler.FO.Intrinsic.System

open Chart

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {X : Type} [DecidableEq X] {M : System X}
  {ξ : Ordinal.{0}} {l : X → Stamp} {n m : ℕ}

/-- A displayed block, ordered below other displays by inclusion of its points. -/
structure View (M : System X) (ξ : Ordinal.{0}) (l : X → Stamp) where
  size : ℕ
  block : Block size ξ
  points : Fin size ↪ X
  shown : M.Displays l block points

instance : Preorder (M.View ξ l) := Preorder.lift fun A => carrier A.points

noncomputable def gradeBound (M : System X) (ξ : Ordinal.{0}) (l : X → Stamp) : ℕ∞ :=
  ⨆ A : M.View ξ l, (A.block.topGrade : ℕ∞)

def Determines (M : System X) (ξ : Ordinal.{0}) (l : X → Stamp) (f : Fin n ↪ X) :=
  ∀ (C : M.View ξ l) (i : Fin n ↪ Fin C.size), i.trans C.points = f → C.block.Fixed i

def Resolves (M : System X) (ξ : Ordinal.{0}) (l : X → Stamp) :=
  ∃ v, M.Legal (Order.succ ξ) v ∧ (∀ x, (v x).project ξ = l x) ∧
    ∃ x, l x = none ∧ (v x).offset ξ ≠ ⊤

theorem Determines.fixed {f : Fin n ↪ X} (h : M.Determines ξ l f)
    {d : Block m ξ} {g} (i : Fin n ↪ Fin m) (o : M.Displays l d g) (eq : i.trans g = f) :
    d.Fixed i := h ⟨m,d,g,o⟩ i eq

theorem high_of_gradeBound_eq_top (high : M.gradeBound ξ l = ⊤) (k : ℕ) :
    ∃ n, ∃ (b : Block n ξ) (f : Fin n ↪ X), M.Displays l b f ∧ k < b.topGrade := by
  obtain ⟨D,hd⟩ := iSup_eq_top.mp high (k : ℕ∞) (ENat.natCast_lt_top _)
  exact ⟨_,_,_,D.shown,ENat.natCast_lt_natCast.mp hd⟩

namespace View

variable {A B : M.View ξ l}

theorem directed (h : M.Legal ξ l) : IsDirectedOrder (M.View ξ l) := by
  constructor
  intro A B
  obtain ⟨_,_,_,o,s⟩ := h.cover (carrier A.points ∪ carrier B.points)
  exact ⟨⟨_,_,_,o⟩,Finset.subset_union_left.trans s,Finset.subset_union_right.trans s⟩

theorem grade_mono (ab : A ≤ B) : A.block.topGrade ≤ B.block.topGrade := by
  obtain ⟨_,e,_⟩ := A.shown.nested B.shown ab
  simpa only [atGrade_self] using e.atGrade_le ξ

theorem grade_le (A : M.View ξ l) : (A.block.topGrade : ℕ∞) ≤ M.gradeBound ξ l :=
  le_iSup (fun C : M.View ξ l => (C.block.topGrade : ℕ∞)) A

noncomputable def row (A : M.View ξ l) (x : X) : ℕ∞ := by
  classical
  exact if p : x ∈ Set.range A.points then
    ↑(A.block.tables.row (finalTop A.block.label) p.choose) else 0

theorem row_at (A : M.View ξ l) (i) :
    A.row (A.points i) = A.block.tables.row (finalTop A.block.label) i := by
  classical
  have p := Set.mem_range_self (f := A.points) i
  rw [row,dite_eq_left p,A.points.injective p.choose_spec]

theorem restrict_row (ab : A ≤ B) :
    A.block.tables.Lawful (finalTop A.block.label) (B.row ∘ A.points) := by
  obtain ⟨f,e,eq⟩ := A.shown.nested B.shown ab
  apply Tables.lawful_congr _ e.restrict_top_row
  intro i _
  rw [Function.comp_apply,← eq,Function.Embedding.trans_apply,row_at]

theorem row_mono : Monotone (row (M := M) (ξ := ξ) (l := l)) := by
  intro A B ab x
  by_cases p : x ∈ Set.range A.points
  · obtain ⟨i,rfl⟩ := p
    rw [row_at]
    by_cases hi : i ∈ finalTop A.block.label
    · exact (restrict_row ab).row_le hi
    rw [A.block.tables.row_outside hi]
    exact bot_le
  simp [row,p]

noncomputable def limitRow (M : System X) (ξ : Ordinal.{0}) (l : X → Stamp) (x : X) : ℕ∞ :=
  ⨆ C : M.View ξ l, C.row x

theorem approximate (h : M.Legal ξ l) (A : M.View ξ l) (j : ℕ) :
    ∃ B ≥ A, ∀ C ≥ B, ∀ i ∈ finalTop A.block.label,
      min (C.row (A.points i)) (j : ℕ∞) = min (limitRow M ξ l (A.points i)) j := by
  let := directed h
  let : Nonempty (M.View ξ l) := ⟨A⟩
  obtain ⟨D,cap⟩ := Tables.finite_cap_attained (fun C : M.View ξ l => C.row ∘ A.points)
    (fun _ _ le i => row_mono le (A.points i)) (finalTop A.block.label) j
  obtain ⟨B,ab,db⟩ := exists_ge_ge A D
  exact ⟨B,ab,fun C bc => cap C (db.trans bc)⟩

theorem lawful_limit (h : M.Legal ξ l) (A : M.View ξ l) :
    A.block.tables.Lawful (finalTop A.block.label) (limitRow M ξ l ∘ A.points) := by
  apply Tables.lawful_of_finite_caps
  intro j
  obtain ⟨B,ab,cap⟩ := A.approximate h j
  exact ⟨_,restrict_row ab,cap B le_rfl⟩

/-- A finite limiting row at a survivor already gives a legal resolving lift. -/
theorem resolves (h : M.Legal ξ l) (A : M.View ξ l) {i} (hi : i ∈ finalTop A.block.label)
    (finite : limitRow M ξ l (A.points i) ≠ ⊤) : M.Resolves ξ l := by
  let v (x : X) := (l x).or (Stamp.depart ξ (limitRow M ξ l x))
  refine ⟨v,⟨?_,?_⟩,?_,A.points i,(A.shown.2 i).trans (mem_finalTop.mp hi),?_⟩
  · intro x
    cases hx : l x with
    | none => simpa [v,hx] using Stamp.visible_depart ξ (limitRow M ξ l x)
    | some w => simpa [v,hx] using Stamp.project_of_visible (Order.le_succ ξ) (h.visible x)
  · intro n a f o β lt
    let C : M.View ξ l := ⟨n,h.chart o,f,h.shows o⟩
    exact (C.block.appendBlock (C.lawful_limit h)).blocks β lt
  · intro x
    cases hx : l x with
    | none => simpa [v,hx] using Stamp.project_depart ξ (limitRow M ξ l x)
    | some w => simpa [v,hx] using h.visible x
  · unfold v
    rw [A.shown.2,mem_finalTop.mp hi,Option.none_or]
    exact (Stamp.offset_depart ξ ((A.lawful_limit h).pos hi)).trans_ne finite

end View

/-- Find a nonminimal cover whose rows support the entire request at once. -/
theorem Legal.support (h : M.Legal ξ l)
    (stop : M.gradeBound ξ l = ⊤ → ¬ M.Resolves ξ l)
    (free : ∀ B : M.View ξ l, ¬ M.Determines ξ l B.points)
    (A : M.View ξ l) {j : ℕ} (allowed : (j : ℕ∞) ≤ M.gradeBound ξ l) :
    ∃ (C : M.View ξ l) (f : Fin A.size ↪ Fin C.size),
      A.block.Embeds C.block f ∧ f.trans C.points = A.points ∧ ¬ C.block.Fixed f ∧
      j ≤ C.block.topGrade ∧
      ∀ i ∈ finalTop A.block.label, j ≤ C.block.tables.row (finalTop C.block.label) (f i) := by
  let := View.directed h
  let : Nonempty (M.View ξ l) := ⟨A⟩
  obtain ⟨Q,aq,cap⟩ := A.approximate h j
  have large : ∃ B ≥ Q, j ≤ B.block.topGrade ∧
      (M.gradeBound ξ l = ⊤ ∨ M.gradeBound ξ l = B.block.topGrade) := by
    by_cases high : M.gradeBound ξ l = ⊤
    · obtain ⟨D,hd⟩ := iSup_eq_top.mp high (j : ℕ∞) (ENat.natCast_lt_top _)
      obtain ⟨B,qb,db⟩ := exists_ge_ge Q D
      exact ⟨B,qb,(ENat.natCast_lt_natCast.mp hd).le.trans (View.grade_mono db),.inl high⟩
    obtain ⟨D,hd⟩ := ENat.exists_eq_iSup_of_lt_top (lt_top_iff_ne_top.mpr high)
    obtain ⟨B,qb,db⟩ := exists_ge_ge Q D
    have eq := le_antisymm B.grade_le (hd.symm.trans_le (ENat.natCast_le_natCast.mpr
      (View.grade_mono db)))
    exact ⟨B,qb,ENat.natCast_le_natCast.mp (allowed.trans_eq eq.symm),.inr eq.symm⟩
  obtain ⟨B,qb,big,bound⟩ := large
  obtain ⟨u,hu,eu⟩ := A.shown.nested B.shown (aq.trans qb)
  have bad := free B
  unfold Determines at bad
  push Not at bad
  obtain ⟨C,v,ev,nm⟩ := bad
  have bc : B ≤ C := by
    change carrier B.points ⊆ carrier C.points
    rw [← ev,carrier,← Finset.map_map]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  obtain ⟨w,hw,ew⟩ := B.shown.nested C.shown bc
  have vw : v = w := Function.Embedding.ext fun i => C.points.injective
    (DFunLike.congr_fun (ev.trans ew.symm) i)
  subst v
  have full := big.trans (View.grade_mono bc)
  refine ⟨C,u.trans w,hu.comp hw,?_,fun fixed => nm (hw.fixed_comp.mp fixed).1,full,?_⟩
  · change u.trans (w.trans C.points) = A.points
    rw [ew,eu]
  intro i hi
  rcases bound with high | maxGrade
  · have lim : View.limitRow M ξ l (A.points i) = ⊤ :=
      by_contra fun ne => stop high (A.resolves h hi ne)
    have obs := cap C (qb.trans bc) i hi
    rw [lim,min_eq_right le_top,← eu,Function.Embedding.trans_apply,← ew,
      Function.Embedding.trans_apply,View.row_at] at obs
    exact ENat.natCast_le_natCast.mp (min_eq_right_iff.mp obs)
  · have eq := le_antisymm (View.grade_mono bc)
      (ENat.natCast_le_natCast.mp (C.grade_le.trans_eq maxGrade))
    have row := C.block.legal.nonminimal ((hw.closed _).mp B.block.tables.univ_closed)
      nm (by erw [hw.trace_top,← hw.grade_map]; exact eq)
    have top := mem_finalTop.mpr ((hu.label i).symm.trans (mem_finalTop.mp hi))
    exact full.trans_eq (row _ (hw.trace_top ▸ Finset.mem_map_of_mem w top)).symm

private theorem fixed_of_equal_size (d : Block m ξ) (f : Fin n ↪ Fin m) (eq : n = m) :
    d.Fixed f := by
  have all : carrier f = Finset.univ := Finset.eq_univ_of_card _ (by simp [carrier,eq])
  intro W _ trace
  simpa only [all,Finset.inter_univ] using trace

private theorem receive_front (r : M.Receiver ξ l)
    (stop : M.gradeBound ξ l = ⊤ → ¬ M.Resolves ξ l)
    (free : ∀ B : M.View ξ l, ¬ M.Determines ξ l B.points)
    {k : ℕ} {a : Block n ξ} {d : Block (n+k) ξ} {x}
    (root : M.Displays l a x) (ok : Admitted _ (zero d))
    (fits : a.Embeds d (Fin.castAddEmb k)) (allowed : (d.topGrade : ℕ∞) ≤ M.gradeBound ξ l) :
    ∃ g, M.Displays l d g ∧ (Fin.castAddEmb k).trans g = x := by
  cases k with
  | zero => exact r.receive root ok fits (fixed_of_equal_size d _ rfl)
  | succ k =>
    let A : M.View ξ l := ⟨n,a,x,root⟩
    obtain ⟨C,f,hf,eq,nm,big,rows⟩ := r.toLegal.support stop free A allowed
    have lt : n < C.size := by
      have le : n ≤ C.size := by simpa [A] using Fintype.card_le_of_injective f f.injective
      exact le.lt_of_ne fun e => nm (fixed_of_equal_size C.block f e)
    let p := FO.placement f (k+1) True
    obtain ⟨_,_,u,ad,left,right,fixed⟩ := fit_admitted p trivial
      (Nat.lt_add_of_pos_right (Nat.succ_pos _)) (Nat.add_lt_add_right lt _)
      (M.admitted C.shown.1) ok hf fits nm big rows
    obtain ⟨g,hg,eg⟩ := r.receive C.shown ad left fixed
    refine ⟨_,hg.restrict right,?_⟩
    change ((Fin.castAddEmb (k+1)).trans p.right).trans (u.trans g) = x
    rw [← p.commute]
    change f.trans ((p.left.trans u).trans g) = x
    rw [eg]
    exact eq

/-- Without a determining root, admission and grade characterize realizability. -/
theorem Receiver.terminal_exact (r : M.Receiver ξ l)
    (stop : M.gradeBound ξ l = ⊤ → ¬ M.Resolves ξ l)
    (free : ∀ B : M.View ξ l, ¬ M.Determines ξ l B.points)
    {a : Block n ξ} {d : Block m ξ} {x i}
    (root : M.Displays l a x) (fits : a.Embeds d i) :
    (∃ g, M.Displays l d g ∧ i.trans g = x) ↔
      Admitted m (zero d) ∧ (d.topGrade : ℕ∞) ≤ M.gradeBound ξ l := by
  constructor
  · rintro ⟨g,hg,_⟩
    exact ⟨M.admitted hg.1,(⟨m,d,g,hg⟩ : M.View ξ l).grade_le⟩
  rintro ⟨ok,allowed⟩
  obtain ⟨k,e,eq⟩ := enumerate_node i
  have front : i.trans e.symm.toEmbedding = Fin.castAddEmb k :=
    Function.Embedding.ext fun j => e.symm_apply_eq.mpr (eq j).symm
  have back := d.reindex_embeds e
  have emb := fits.comp (back.inverse e)
  rw [front] at emb
  have le : (d.reindex e).topGrade ≤ d.topGrade := by
    simpa only [atGrade_self] using back.atGrade_le ξ
  obtain ⟨g,hg,eg⟩ := receive_front r stop free root (hereditary ok (emb_project back bot_le))
    emb ((ENat.natCast_le_natCast.mpr le).trans allowed)
  refine ⟨_,hg.restrict (back.inverse e),?_⟩
  change (i.trans e.symm.toEmbedding).trans g = x
  rw [front,eg]

theorem Receiver.terminal_alternative (r : M.Receiver ξ l)
    (stop : M.gradeBound ξ l = ⊤ → ¬ M.Resolves ξ l) :
    (∃ A : M.View ξ l, M.Determines ξ l A.points) ∨
    ∀ {n m} {a : Block n ξ} {d : Block m ξ} {x i}, M.Displays l a x →
      a.Embeds d i → Admitted m (zero d) → (d.topGrade : ℕ∞) ≤ M.gradeBound ξ l →
      ∃ g, M.Displays l d g ∧ i.trans g = x := by
  by_cases seed : ∃ A : M.View ξ l, M.Determines ξ l A.points
  · exact .inl seed
  exact .inr fun root fits ok allowed =>
    (r.terminal_exact stop (not_exists.mp seed) root fits).mpr ⟨ok,allowed⟩

end VCSimpler.FO.Intrinsic.System
