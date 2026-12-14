module

public import VCSimpler.ColoredSpan

/-! # Named bounds and independent protections for arbitrary spans -/

@[expose] public section

namespace VCSimpler.Chart

/-- The index is the number of points, so that a penultimate chart
can be taken with one fewer point. -/
structure Painted (ξ : Ordinal.{0}) (n : ℕ) where
  chart : Chart (Fin n) ξ
  ink : Fin n → ℕ
  law : chart.tables.ColorLaw ink

namespace Painted

variable {ξ : Ordinal.{0}} {a n m k : ℕ}
  {A : Painted ξ a} {C : Painted ξ n} {D : Painted ξ m} {G : Painted ξ k}
  {f : Fin a ↪ Fin n} {g : Fin a ↪ Fin m}

def Along (A : Painted ξ a) (C : Painted ξ n) (f : Fin a ↪ Fin n) :=
  A.chart.Embeds C.chart f ∧ ∀ i, C.ink (f i) = A.ink i

def Active (C : Painted ξ n) (t : ℕ) :=
  ∃ i ∈ finalTop C.chart.label, C.ink i = t

def Dom (C : Painted ξ n) (D : Painted ξ m) :=
  D.chart.topGrade ≤ C.chart.topGrade ∧
    (C.chart.topGrade ≤ 1 → ∀ t, D.Active t → C.Active t)

def Allows (C : Painted ξ n) (f : Fin a ↪ Fin n) (D : Painted ξ m) :=
  ¬ C.chart.Fixed f ∧ C.chart.Flat ∧ C.Dom D

theorem Dom.trans (p : C.Dom D) (q : D.Dom G) : C.Dom G :=
  ⟨q.1.trans p.1,fun h t s => p.2 h t (q.2 (p.1.trans h) t s)⟩

theorem Along.dom (h : A.Along C f) : C.Dom A := by
  refine ⟨by simpa only [atGrade_self] using h.1.atGrade_le ξ,?_⟩
  rintro _ t ⟨i,hi,rfl⟩
  exact ⟨f i,mem_finalTop.mpr ((h.1.label i).symm.trans (mem_finalTop.mp hi)),h.2 i⟩

theorem Along.of_fixed (h : A.Along C f) (m : C.chart.Fixed f) : A.Dom C := by
  refine ⟨(h.1.fixed_grade m).ge,?_⟩
  rintro small t ⟨i,hi,rfl⟩
  have cl := (h.1.closed _).mp A.chart.tables.univ_closed
  obtain ⟨j,hj,hf,e⟩ := C.law cl ((h.1.fixed_grade m).symm.trans_le small) m i hi
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hf
  exact ⟨x,mem_finalTop.mpr ((h.1.label x).trans (mem_finalTop.mp hj)),(h.2 x).symm.trans e⟩

structure Joined (C : Painted ξ n) (D : Painted ξ m) (f : Fin a ↪ Fin n) (g : Fin a ↪ Fin m)
    (L R : Prop) (G : Painted ξ k) (l : Fin n ↪ Fin k) (r : Fin m ↪ Fin k) : Prop where
  left : C.Along G l
  right : D.Along G r
  comm : f.trans l = g.trans r
  size : k+a = n+m
  cover : ∀ x, (∃ i, l i = x) ∨ ∃ j, r j = x
  grades : ∀ β, G.chart.atGrade β = max (C.chart.atGrade β) (D.chart.atGrade β)
  ml : G.chart.Fixed l ↔ D.chart.Fixed g ∨ L
  mr : G.chart.Fixed r ↔ C.chart.Fixed f ∨ R

variable {l : Fin n ↪ Fin k} {r : Fin m ↪ Fin k} {L R : Prop}

theorem Joined.swap (h : Joined C D f g L R G l r) : Joined D C g f R L G r l :=
  ⟨h.right,h.left,h.comm.symm,h.size.trans (add_comm ..),fun i => (h.cover i).symm,
    fun β => (h.grades β).trans (max_comm ..),h.mr,h.ml⟩

theorem Joined.dom {u} {U : Painted ξ u} (h : Joined C D f g L R G l r)
    (p : U.Dom C) (q : U.Dom D) : U.Dom G := by
  refine ⟨?_,?_⟩
  · have ht := h.grades ξ
    simp only [atGrade_self] at ht
    exact ht.trans_le (max_le p.1 q.1)
  · rintro small t ⟨x,hx,rfl⟩
    rcases h.cover x with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact p.2 small _ ⟨i,mem_finalTop.mpr ((h.left.1.label i).trans
        (mem_finalTop.mp hx)),(h.left.2 i).symm⟩
    · exact q.2 small _ ⟨j,mem_finalTop.mpr ((h.right.1.label j).trans
        (mem_finalTop.mp hx)),(h.right.2 j).symm⟩

def Joinable (C : Painted ξ n) (D : Painted ξ m) (f : Fin a ↪ Fin n) (g : Fin a ↪ Fin m) :=
  ∀ L R : Prop, (L → C.Allows f D) → (R → D.Allows g C) →
    ∃ (k : ℕ) (G : Painted ξ k) (l : Fin n ↪ Fin k) (r : Fin m ↪ Fin k), Joined C D f g L R G l r

theorem Joinable.swap (h : Joinable C D f g) : Joinable D C g f := by
  intro L R hl hr
  obtain ⟨k,G,l,r,s⟩ := h R L hr hl
  exact ⟨k,G,r,l,s.swap⟩

private theorem degenerate {D : Painted ξ a} {g : Fin a ↪ Fin a}
    (hc : A.Along C f) (hd : A.Along D g) : Joinable C D f g := by
  intro L R hl hr
  obtain ⟨k,G,u,l,r,hc',hd',eq,law,sz,ul,ur,cov,gr,ml,mr⟩ :=
    colored_span hc.1 hd.1 C.law D.law (fun i => (hc.2 i).trans (hd.2 i).symm)
  exact ⟨k,⟨G,u,law⟩,l,r,⟨hc',ul⟩,⟨hd',ur⟩,eq,sz,cov,gr,
    iff_of_true (ml.mpr (D.chart.fixed_onto _)) (.inl (D.chart.fixed_onto _)),
    mr.trans (or_iff_left fun h => (hr h).1 (D.chart.fixed_onto _)).symm⟩

private theorem route_left {P L M : Prop} : ((M ∨ L ∧ P) ∨ L ∧ ¬P) ↔ M ∨ L := by
  tauto

private theorem route_right {P R M : Prop} :
    (P ∨ R ∧ ¬P) ∧ (M ∨ R) ↔ P ∧ M ∨ R := by
  tauto

private theorem paste {b : ℕ} {B : Painted ξ b} {s : Fin a ↪ Fin b} {t : Fin b ↪ Fin n}
    (bc : B.Along C t) (first : Joinable B D s g)
    (second : ∀ {v} {V : Painted ξ v} {i : Fin b ↪ Fin v}, B.Along V i →
      v+a = b+m → Joinable C V t i) :
    Joinable C D (s.trans t) g := by
  intro L R hl hr
  let P := C.chart.Fixed t
  have allow : L ∧ P → B.Allows s D := by
    rintro ⟨req,fix⟩
    obtain ⟨nm,flat,dom⟩ := hl req
    exact ⟨fun h => nm (bc.1.fixed_comp.mpr ⟨fix,h⟩),(bc.1.fixed_flat fix).mpr flat,
      (bc.of_fixed fix).trans dom⟩
  obtain ⟨v,V,i,j,h⟩ := first (L ∧ P) R allow (fun r =>
    ⟨(hr r).1,(hr r).2.1,(hr r).2.2.trans bc.dom⟩)
  have al : L ∧ ¬P → C.Allows t V :=
    fun u => ⟨u.2,(hl u.1).2.1,h.dom bc.dom (hl u.1).2.2⟩
  have ar : R ∧ ¬P → V.Allows i C := by
    rintro ⟨req,nm⟩
    have fix := h.mr.mpr (.inr req)
    exact ⟨fun m => (h.ml.mp m).elim (hr req).1 (fun x => nm x.2),
      (h.right.1.fixed_flat fix).mp (hr req).2.1,h.right.dom.trans (hr req).2.2⟩
  obtain ⟨w,W,x,y,u⟩ := second h.left h.size (L ∧ ¬P) (R ∧ ¬P) al ar
  refine ⟨w,W,x,j.trans y,u.left,
    ⟨h.right.1.comp u.right.1,fun z => (u.right.2 _).trans (h.right.2 z)⟩,?_,?_,?_,?_,?_,?_⟩
  · change s.trans (t.trans x) = (g.trans j).trans y
    rw [u.comm,← h.comm]
    rfl
  · have := h.size
    have := u.size
    omega
  · intro z
    rcases u.cover z with left | ⟨p,rfl⟩
    · exact .inl left
    rcases h.cover p with ⟨q,rfl⟩ | ⟨q,rfl⟩
    · exact .inl ⟨t q,congrArg (fun e : Fin b ↪ Fin w => e q) u.comm⟩
    · exact .inr ⟨q,rfl⟩
  · intro β
    rw [u.grades,h.grades,← max_assoc,max_eq_left (bc.1.atGrade_le β)]
  · rw [u.ml,h.ml]
    exact route_left
  · rw [u.right.1.fixed_comp,u.mr,h.mr,bc.1.fixed_comp]
    exact route_right

theorem Joined.meet (h : Joined C D f g L R G l r) :
    carrier l ∩ carrier r = carrier (f.trans l) := by
  have cov : carrier l ∪ carrier r = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rcases h.cover x with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_univ j))
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    apply Finset.mem_inter.mpr
    exact ⟨Finset.mem_map_of_mem l (Finset.mem_univ (f i)),
      Finset.mem_map.mpr ⟨g i,Finset.mem_univ _,congrArg (fun e : Fin a ↪ Fin k => e i) h.comm.symm⟩⟩
  · have count := Finset.card_union_add_card_inter (carrier l) (carrier r)
    rw [cov] at count
    simp only [carrier,Finset.card_map,Finset.card_univ,Fintype.card_fin] at count ⊢
    have := h.size
    omega

private theorem sees_side {B : Chart (Fin k) ξ} (hl : C.chart.Embeds B l)
    (hr : D.chart.Embeds B r) (u : Fin k → ℕ) (ul : ∀ i, u (l i) = C.ink i)
    (ur : ∀ j, u (r j) = D.ink j) (cov : ∀ x, (∃ i, l i = x) ∨ ∃ j, r j = x)
    (dom : C.Dom D) (small : C.chart.topGrade ≤ 1) :
    Sees u (finalTop B.label) (carrier l) := by
  intro x hx
  rcases cov x with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · exact ⟨l i,hx,Finset.mem_map_of_mem l (Finset.mem_univ i),rfl⟩
  · have jt := mem_finalTop.mpr ((hr.label j).trans (mem_finalTop.mp hx))
    obtain ⟨i,hi,eq⟩ := dom.2 small _ ⟨j,jt,(ur j).symm⟩
    exact ⟨l i,mem_finalTop.mpr ((hl.label i).symm.trans (mem_finalTop.mp hi)),
      Finset.mem_map_of_mem l (Finset.mem_univ i),(ul i).trans eq⟩

private theorem elementary (hc : A.Along C f) (hd : A.Along D g)
    (ls : n = a+1) (rs : m = a+1) : Joinable C D f g := by
  intro L R al ar
  obtain ⟨k,B,c,l,r,hc',hd',eq,law,sz,ul,ur,cov,gr,ml,mr⟩ :=
    colored_span hc.1 hd.1 C.law D.law (fun i => (hc.2 i).trans (hd.2 i).symm)
  have base : Joined C D f g False False ⟨B,c,law⟩ l r :=
    ⟨⟨hc',ul⟩,⟨hd',ur⟩,eq,sz,cov,gr,by simpa using ml,by simpa using mr⟩
  have all : carrier l ∪ carrier r = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rcases cov x with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_univ j))
  let p : Placement f g (Fin k) := ⟨l,r,by simp; omega,by simp; omega,True,eq,all,base.meet⟩
  let J := p.join hc.1 hd.1
  let u := p.input hc.1 hd.1
  let H := u.labelData.joinWith L R
  let T := finalTop H.label
  have hl := Placement.embeds_of_exact C.chart p.left H (u.selected_exact_left L R)
  have hr := Placement.embeds_of_exact D.chart p.right H (u.selected_exact_right L R)
  have ol : J.overlap = (carrier f).map p.left := p.meet.trans (Finset.map_map ..).symm
  have orr : J.overlap = (carrier g).map p.right :=
    p.meet.trans ((congrArg carrier p.commute).trans (Finset.map_map ..).symm)
  have cl : J.left.grade T = C.chart.topGrade := C.chart.piece_grade_trace _ hl.trace_top
  have cr : J.right.grade T = D.chart.topGrade := D.chart.piece_grade_trace _ hr.trace_top
  have valid : H.tables.ColorLaw c := by
    have lc : C.chart.tables.ColorLaw (c ∘ l) := by rw [show c ∘ l = C.ink from funext ul]; exact C.law
    have rc : D.chart.tables.ColorLaw (c ∘ r) := by rw [show c ∘ r = D.ink from funext ur]; exact D.law
    apply u.labelData.colorLaw c L R (piece_colors (f := p.left) lc) (piece_colors (f := p.right) rc)
    · exact fun h s => sees_side hl hr c ul ur cov (al h).2.2
        (cl.symm.trans_le (max_le_iff.mp s).1)
    · exact fun h s => sees_side hr hl c ur ul (fun x => (cov x).symm) (ar h).2.2
        (cr.symm.trans_le (max_le_iff.mp s).2)
  refine ⟨k,⟨H,c,valid⟩,l,r,⟨hl,ul⟩,⟨hr,ur⟩,eq,sz,cov,?_,?_,?_⟩
  · intro β
    exact (J.tables_grade _ _ _).trans
      ((J.tables_grade u.labelData.protection u.labelData.installed.toRows _).symm.trans
        (p.grade_start hc.1 hd.1 β))
  · refine (u.labelData.selected_left L R T rfl ?_).trans (or_congr (hr.piece_minimal orr) Iff.rfl)
    intro h
    obtain ⟨nm,flat,dom⟩ := al h
    exact ⟨trivial,mt (hl.piece_minimal ol).mp nm,
      (max_eq_left (cr.trans_le (dom.1.trans_eq cl.symm))).symm,hl.piece_flat flat⟩
  · refine (u.labelData.selected_right L R T rfl ?_).trans (or_congr (hl.piece_minimal ol) Iff.rfl)
    intro h
    obtain ⟨nm,flat,dom⟩ := ar h
    exact ⟨mt (hr.piece_minimal orr).mp nm,
      (max_eq_right (cl.trans_le (dom.1.trans_eq cr.symm))).symm,hr.piece_flat flat⟩

private theorem step (hc : A.Along C f) (hd : A.Along D g) (big : a + 1 < n)
    (ih : ∀ {i j k} {X : Painted ξ i} {Y : Painted ξ j} {Z : Painted ξ k}
      {p : Fin i ↪ Fin j} {q : Fin i ↪ Fin k},
      j+k-2*i < n+m-2*a → X.Along Y p → X.Along Z q → Joinable Y Z p q) :
    Joinable C D f g := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨B,b,t,eq,hb,ht⟩ := hc.1.factor (by omega)
    subst f
    let P : Painted ξ n := ⟨B,C.ink ∘ t,ht.colors C.law⟩
    have ap : A.Along P b := ⟨hb,hc.2⟩
    have pc : P.Along C t := ⟨ht,fun _ => rfl⟩
    have am : a ≤ m := by simpa using Fintype.card_le_of_injective _ g.injective
    refine paste pc (ih ?_ ap hd) ?_
    · omega
    · intro v V i hv sz
      exact ih (by omega) pc hv

/-- All four choices of protection, with their precise eligibility tests,
on arbitrary finite colored charts. The two images cover the output and
intersect exactly on the given root by `Joined.meet`. -/
theorem amalgamate (hc : A.Along C f) (hd : A.Along D g) : Joinable C D f g := by
  suffices aux : ∀ len, ∀ {a n m} {A : Painted ξ a} {C : Painted ξ n} {D : Painted ξ m}
      {f : Fin a ↪ Fin n} {g : Fin a ↪ Fin m},
      n+m-2*a = len → A.Along C f → A.Along D g → Joinable C D f g from
    aux _ rfl hc hd
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro a n m A C D f g hlen l r
    subst len
    have an : a ≤ n := by simpa using Fintype.card_le_of_injective _ f.injective
    have am : a ≤ m := by simpa using Fintype.card_le_of_injective _ g.injective
    by_cases e : a = n
    · subst n
      exact (degenerate r l).swap
    by_cases e' : a = m
    · subst m
      exact degenerate l r
    by_cases left : a+1 < n
    · apply step l r left
      intro i j k X Y Z p q lt
      exact ih _ lt rfl
    by_cases right : a+1 < m
    · apply Joinable.swap
      apply step r l right
      intro i j k X Y Z p q lt
      exact ih _ (by rw [add_comm n m]; exact lt) rfl
    exact elementary l r (by omega) (by omega)

end VCSimpler.Chart.Painted
