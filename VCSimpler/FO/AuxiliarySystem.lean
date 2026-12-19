module

public import VCSimpler.FO.AuxiliaryCharts
public import VCSimpler.FO.AuxiliaryOverlap
public import VCSimpler.FO.AuxiliaryPreimages

/-! # The system of surviving points

A late comparison of two enumerations recovers their tables on every
common finite subset, even when that subset is not a subblock.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset UnsignedCode

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {l : Laws M} {p : ℕ → M} {n m : ℕ}
  {e : Fin n ↪ Point l p} {f : Fin m ↪ Point l p}
  {q : Data (Fin n)} {s : Data (Fin m)}

/-- Finitely many identifications in the quotient are simultaneous. -/
theorem synchronize (r : Fin n → Run p) (t : Fin m → Run p)
    (hr : ∀ x, point l (r x) = e x) (ht : ∀ y, point l (t y) = f y) :
    ∃ k, ∀ i ≥ k, ∀ x y, e x = f y → (r x).edge i = (t y).edge i := by
  classical
  have bound (a : Fin n × Fin m) : ∃ k, ∀ i ≥ k,
      e a.1 = f a.2 → (r a.1).edge i = (t a.2).edge i := by
    by_cases eq : e a.1 = f a.2
    · obtain ⟨k,hk⟩ := (point_eq_iff l _ _).mp ((hr _).trans (eq.trans (ht _).symm))
      exact ⟨k,fun i hi _ => hk i hi⟩
    · exact ⟨0,fun _ _ h => (eq h).elim⟩
  choose k hk using bound
  exact ⟨univ.sup k,fun i hi x y =>
    hk (x,y) i ((le_sup (f := k) (mem_univ _)).trans hi)⟩

theorem Chart.agree (he : Chart e q) (hf : Chart f s) (B : Finset (Fin n))
    (C : Finset (Fin m)) (eq : B.map e = C.map f) :
    (q.part B ↔ s.part C) ∧ q.grade B = s.grade C ∧
      ∀ x ∈ B, ∀ y ∈ C, e x = f y → q.row B x = s.row C y := by
  obtain ⟨_,r,hr,k,hr'⟩ := he
  obtain ⟨_,t,ht,j,ht'⟩ := hf
  obtain ⟨a,ha⟩ := synchronize r t hr ht
  let i := max (max k j) a
  obtain ⟨U,D,g,_,hg⟩ := hr' i (le_max_of_le_left (le_max_left _ _))
  obtain ⟨V,E,h,_,hh⟩ := ht' i (le_max_of_le_left (le_max_right _ _))
  have same (x y) (xy : e x = f y) : D.actual (g x) = E.actual (h y) :=
    (hg x).trans ((ha i (le_max_right _ _) _ _ xy).trans (hh y).symm)
  have masks : (B.map g.toEmbedding).map D.actual = (C.map h.toEmbedding).map E.actual := by
    rw [map_map,map_map]
    ext u
    constructor
    · intro hu
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
      have hxy : e x ∈ C.map f := eq ▸ mem_map_of_mem e hx
      obtain ⟨y,hy,ey⟩ := mem_map.mp hxy
      exact mem_map.mpr ⟨y,hy,(same _ _ ey.symm).symm⟩
    · intro hu
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hu
      have hxy : f y ∈ B.map e := eq.symm ▸ mem_map_of_mem f hy
      obtain ⟨x,hx,ex⟩ := mem_map.mp hxy
      exact mem_map.mpr ⟨x,hx,same _ _ ex⟩
  obtain ⟨part,grade,row⟩ := D.agree E _ _ masks
  refine ⟨(g.part _).trans (part.trans (h.part _).symm),
    (g.grade _).symm.trans (grade.trans (h.grade _)),?_⟩
  intro x hx y hy xy
  exact (g.row B x).symm.trans ((row _ (mem_map_of_mem _ hx) _
    (mem_map_of_mem _ hy) (same x y xy)).trans (h.row C y))

variable (cofinal : l.order.Cofinal) (path : MarkedPath p)

/-- All stable readings, with no choice of a preferred representative. -/
noncomputable def atlas : Unsigned.Atlas (Point l p) where
  chart := Chart
  admitted h := h.1
  cover := chart_cover cofinal (Preimages.onto l) path
  agree := Chart.agree

variable [DecidableEq (Point l p)]

/-- The actual unsigned system in a cofinal path model. -/
noncomputable def system : Unsigned.System (Point l p) :=
  (atlas cofinal path).system

theorem system_reads (h : Chart e q) :
    Unsigned.enumerate (system cofinal path).data e = q :=
  (atlas cofinal path).enumerate_eq h

theorem system_unique (a : Unsigned.System (Point l p))
    (h : ∀ {n} {e : Fin n ↪ Point l p} {q}, Chart e q → Unsigned.enumerate a.data e = q) :
    a = system cofinal path := (atlas cofinal path).unique a h

theorem system_height [Countable M] :
    ∃! ξ, (system cofinal path).IsHeight ξ := by
  let a := system cofinal path
  exact ⟨a.height,a.height_spec,fun _ h => a.height_unique h⟩

end VCSimpler.FO.Auxiliary.Survival
