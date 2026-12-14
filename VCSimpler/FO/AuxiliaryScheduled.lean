module

public import VCSimpler.FO.AuxiliarySystemIso

/-! # The union of the scheduled blocks

Stage i uses level i+1. Label the edges of the selected block by points
of the prescribed system. Labels persist along the chosen transfers.
Scheduling at level one ensures that every surviving run obtains a label.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset UnsignedCode

variable {M X : Type} [lang.Structure M] [DecidableEq M] [DecidableEq X]
  {l : Laws M} {p : ℕ → M} {s : Unsigned.System X}

/-- An increasing exhaustion written in the coordinates of the actual
decoded blocks. The step condition includes the inclusion of the label
sets. Closedness of each label set follows from the displayed table. -/
structure Scheduled (l : Laws M) (p : ℕ → M) (s : Unsigned.System X) where
  U : ℕ → Finset M
  F : ∀ i, DecodedBlock l.toLocalLaws (i+1) (U i)
  label : ∀ i, Fin (F i).k ↪ X
  read : ∀ i, Unsigned.enumerate s.data (label i) = (F i).p
  exhaust : ∀ x, ∃ i a, label i a = x
  step : ∀ i a, ∃ b, label (i+1) b = label i a ∧
    Moves (i+1) (p (i+1)) ((F i).actual a) ((F (i+1)).actual b)
  visit : ∀ r : Run p, ∃ i, r.edge i ∈ edgesOn l.toLocalLaws (i+1) (U i)

namespace Scheduled

omit [DecidableEq X] in
/-- Only the finite prefix through the scheduled transition needs to be
tested. A level-one edge whose trajectory stops earlier imposes no test. -/
theorem visit_of_schedule (l : Laws M) (p : ℕ → M) (U : ℕ → Finset M) (e : ℕ → M)
    (cover : ∀ x, Vertex 0 x → ∃ i, e i = x)
    (check : ∀ i (a : ℕ → Finset M), a 0 = {e i} →
      (∀ j ≤ i, Moves (j+1) (p (j+1)) (a j) (a (j+1))) →
      a i ∈ edgesOn l.toLocalLaws (i+1) (U i)) :
    ∀ r : Run p, ∃ i, r.edge i ∈ edgesOn l.toLocalLaws (i+1) (U i) := by
  intro r
  obtain ⟨x,hx,eq⟩ := r.singleton l
  obtain ⟨i,rfl⟩ := cover x hx
  exact ⟨i,check i r.edge eq (fun j _ => r.follows j (Nat.zero_le _))⟩

variable (Q : Scheduled l p s) {r t : Run p} {x y : X} {i j : ℕ}

theorem closed (i : ℕ) : s.data.part (univ.map (Q.label i)) := by
  change (Unsigned.enumerate s.data (Q.label i)).part univ
  rw [Q.read]
  exact (Q.F i).admissible.laws.whole

theorem increasing (i : ℕ) : univ.map (Q.label i) ⊆ univ.map (Q.label (i+1)) := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,_⟩ := Q.step i a
  exact mem_map.mpr ⟨b,mem_univ _,hb⟩

/-- The label seen by a run at a particular stage. -/
def At (r : Run p) (x : X) (i : ℕ) : Prop :=
  ∃ a, Q.label i a = x ∧ (Q.F i).actual a = r.edge i

def Represents (r : Run p) (x : X) : Prop := ∃ i, Q.At r x i

theorem persists (a : Q.At r x i) (le : i ≤ j) : Q.At r x j := by
  induction j,le using Nat.le_induction with
  | base => exact a
  | succ j _ ih =>
    obtain ⟨u,hx,hu⟩ := ih
    obtain ⟨v,hv,move⟩ := Q.step j u
    rw [hu] at move
    exact ⟨v,hv.trans hx,Moves.unique l move (r.follows j (Nat.zero_le _))⟩

theorem represented (r : Run p) : ∃ x, Q.Represents r x := by
  obtain ⟨i,hi⟩ := Q.visit r
  rw [← (Q.F i).univ_map_actual] at hi
  obtain ⟨a,_,eq⟩ := mem_map.mp hi
  exact ⟨_,i,a,rfl,eq⟩

/-- Distinct labels cannot merge. A pair of quotient representatives may
meet before or after their first appearances in the selected blocks. -/
theorem point_iff (a : Q.Represents r x) (b : Q.Represents t y) :
    point l r = point l t ↔ x = y := by
  obtain ⟨i,ai⟩ := a
  obtain ⟨j,bj⟩ := b
  constructor
  · intro eq
    obtain ⟨k,hk⟩ := (point_eq_iff l r t).mp eq
    let n := max (max i j) k
    obtain ⟨u,hu,eu⟩ := Q.persists ai (show i ≤ n by unfold n; omega)
    obtain ⟨v,hv,ev⟩ := Q.persists bj (show j ≤ n by unfold n; omega)
    have uv := (Q.F n).actual.injective (eu.trans ((hk n (le_max_right _ _)).trans ev.symm))
    exact hu.symm.trans ((congrArg (Q.label n) uv).trans hv)
  · rintro rfl
    obtain ⟨u,hu,eu⟩ := Q.persists ai (le_max_left i j)
    obtain ⟨v,hv,ev⟩ := Q.persists bj (le_max_right i j)
    have uv := (Q.label _).injective (hu.trans hv.symm)
    exact Quotient.sound (show r.meet t from ⟨max i j,
      eu.symm.trans ((congrArg (Q.F _).actual uv).trans ev)⟩)

/-- Follow a label which first appears at a possibly high level. Only
the finite initial segment needs preimages. -/
theorem exists_run (path : MarkedPath p) (x : X) : ∃ r : Run p, Q.Represents r x := by
  classical
  obtain ⟨i,a,ha⟩ := Q.exhaust x
  have present (j) (hj : i ≤ j) : ∃ b, Q.label j b = x := by
    induction j,hj using Nat.le_induction with
    | base => exact ⟨a,ha⟩
    | succ j _ ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv,_⟩ := Q.step j u
      exact ⟨v,hv.trans hu⟩
  choose index hindex using present
  let edge (j : ℕ) := if h : i ≤ j then (Q.F j).actual (index j h) else ∅
  have moves : Follows p edge i := by
    intro j hj
    have succ := Nat.le_succ_of_le hj
    obtain ⟨v,hv,move⟩ := Q.step j (index j hj)
    have eq := (Q.label (j+1)).injective
      ((hv.trans (hindex j hj)).trans (hindex (j+1) succ).symm)
    rw [eq] at move
    simpa only [edge,dite_eq_left hj,dite_eq_left succ] using move
  obtain ⟨b,hb,eq⟩ := moves.from_one l (Preimages.onto l) path
  refine ⟨⟨b,hb⟩,i,_,hindex i le_rfl,?_⟩
  exact (show (Q.F i).actual (index i le_rfl) = edge i by simp [edge]).trans (eq i le_rfl).symm

noncomputable def name (z : Point l p) : X := (Q.represented z.out).choose

theorem name_eq (a : Q.Represents r x) : Q.name (point l r) = x :=
  (Q.point_iff (Q.represented (point l r).out).choose_spec a).mp (Quotient.out_eq _)

theorem name_bijective (path : MarkedPath p) : Function.Bijective Q.name := by
  constructor
  · intro z w eq
    have h := (Q.point_iff (Q.represented z.out).choose_spec
      (Q.represented w.out).choose_spec).mpr eq
    exact (Quotient.out_eq z).symm.trans (h.trans (Quotient.out_eq w))
  · intro x
    obtain ⟨r,hr⟩ := Q.exists_run path x
    exact ⟨point l r,Q.name_eq hr⟩

noncomputable def equiv (path : MarkedPath p) : Point l p ≃ X :=
  Equiv.ofBijective Q.name (Q.name_bijective path)

theorem eventually (path : MarkedPath p) (r : Run p) :
    ∃ i, ∀ j ≥ i, Q.At r (Q.equiv path (point l r)) j := by
  obtain ⟨x,i,hi⟩ := Q.represented r
  change ∃ i, ∀ j ≥ i, Q.At r (Q.name (point l r)) j
  rw [Q.name_eq ⟨i,hi⟩]
  exact ⟨i,fun _ hj => Q.persists hi hj⟩

/-- A whole chart, including every point of its decoded block, lies
in one scheduled block at every sufficiently late reading. -/
theorem chart_embedding (path : MarkedPath p) {n : ℕ} {e : Fin n ↪ Point l p}
    {q : Data (Fin n)} (h : Chart e q) :
    ∃ k, ∀ i ≥ k, ∃ a : UnsignedCode.Embedding q (Q.F i).p,
      a.toEmbedding.trans (Q.label i) = e.trans (Q.equiv path).toEmbedding := by
  obtain ⟨_,r,hr,k,hk⟩ := h
  choose j hj using fun x => Q.eventually path (r x)
  refine ⟨max k (univ.sup j),?_⟩
  intro i hi
  obtain ⟨W,D,g,onto,hd⟩ := hk i ((le_max_left _ _).trans hi)
  have late (x) := hj x i ((le_sup (f := j) (mem_univ x)).trans ((le_max_right _ _).trans hi))
  have sub : edgesOn l.toLocalLaws (i+1) W ⊆ edgesOn l.toLocalLaws (i+1) (Q.U i) := by
    intro A hA
    obtain ⟨u,hu⟩ := D.edge.surjective ⟨A,hA⟩
    obtain ⟨x,rfl⟩ := onto u
    obtain ⟨v,_,hv⟩ := late x
    have eq : (Q.F i).actual v = A :=
      hv.trans ((hd x).symm.trans (congrArg Subtype.val hu))
    exact eq ▸ (Q.F i).actual_mem v
  refine ⟨g.trans (D.inclusion (Q.F i) sub),Function.Embedding.ext fun x => ?_⟩
  obtain ⟨v,hv,eq⟩ := late x
  have same : D.inclusion (Q.F i) sub (g x) = v := (Q.F i).actual.injective
    ((D.inclusion_actual (Q.F i) sub (g x)).trans ((hd x).trans eq.symm))
  change Q.label i (D.inclusion (Q.F i) sub (g x)) = Q.equiv path (e x)
  rw [same,hv,hr]

theorem chart_read (path : MarkedPath p) {n : ℕ} {e : Fin n ↪ Point l p}
    {q : Data (Fin n)} (h : Chart e q) :
    Unsigned.enumerate s.data (e.trans (Q.equiv path).toEmbedding) = q := by
  obtain ⟨k,hk⟩ := Q.chart_embedding path h
  obtain ⟨a,ha⟩ := hk k le_rfl
  rw [← ha,s.nested,Q.read]
  exact a.eq_pullback.symm

/-- The finite charts of the prescribed system. -/
def charts (s : Unsigned.System X) : Unsigned.Atlas X where
  chart e q := Admissible q ∧ Unsigned.enumerate s.data e = q
  admitted h := h.1
  cover B := by
    obtain ⟨C,hc,sub⟩ := s.cover B
    obtain ⟨e,he⟩ := Unsigned.System.exists_enum C
    refine ⟨_,e,_,⟨s.admitted e (by rwa [he]),rfl⟩,?_⟩
    rwa [he]
  agree := by
    rintro m n e f _ _ ⟨_,rfl⟩ ⟨_,rfl⟩ B C eq
    simp only [Unsigned.enumerate,eq,true_and]
    intro x _ y _ xy
    rw [xy]

theorem charts_eq (s : Unsigned.System X) : (charts s).system = s :=
  ((charts s).unique s (fun h => h.2)).symm

/-- The chart isomorphism, keeping the given equivalence on points. -/
noncomputable def isoOfCharts {Y : Type} [DecidableEq Y] (a : Unsigned.Atlas Y)
    (s : Unsigned.System X) (e : Y ≃ X)
    (pres : ∀ {n} {f : Fin n ↪ Y} {q}, a.chart f q →
      (charts s).chart (f.trans e.toEmbedding) q) :
    Unsigned.System.Iso a.system s where
  toEquiv := e
  part B := by
    rw [← charts_eq s]
    exact (a.systemIso (charts s) e pres).part B
  grade B := by
    rw [← charts_eq s]
    exact (a.systemIso (charts s) e pres).grade B
  row B x := by
    rw [← charts_eq s]
    exact (a.systemIso (charts s) e pres).row B x

variable [DecidableEq (Point l p)]

/-- The system of survivors is exactly the prescribed union. -/
noncomputable def iso (c : l.order.Cofinal) (hp : MarkedPath p) :
    Unsigned.System.Iso (system (l := l) c hp) s :=
  isoOfCharts (atlas (l := l) c hp) s (Q.equiv hp) (fun h => ⟨h.1,Q.chart_read hp h⟩)

theorem iso_apply (c : l.order.Cofinal) (hp : MarkedPath p) (a : Q.At r x i) :
    Q.iso c hp (point l r) = x :=
  Q.name_eq ⟨i,a⟩

end Scheduled
end VCSimpler.FO.Auxiliary.Survival
