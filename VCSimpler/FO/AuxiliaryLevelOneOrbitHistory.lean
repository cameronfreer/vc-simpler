module

public import VCSimpler.FO.AuxiliaryLevelOneOrbitLift
public import VCSimpler.FO.AuxiliaryLevelOneLifeProfiles

/-! # Lifting finite lifetimes and individual surviving runs -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LevelOneOrbit

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open scoped Classical
open Survival
open Survival.StableMatch CutLift CutLift.Concrete Unsigned.System

variable {M : Type} [lang.Structure M] [DecidableEq M] {A : Laws M}
  {p : ℕ → M} {U V : ℕ → Finset M} {i : ℕ} {x y : M}

theorem run_edge (A : Laws M) (r : Run p) (h : r.edge 0 = {x}) : Rado.E x := by
  obtain ⟨a,ha,e⟩ := r.follows.listed A
  have eq : a = fun _ => x := by
    funext j
    apply mem_singleton.mp
    rw [← h,← e]
    exact mem_image_of_mem _ (mem_univ _)
  rw [eq] at ha
  exact (Rado.edge_iff A x).mpr ha.1

theorem run_track (A : Laws M) (hp : MarkedPath p) (r : Run p) (h : r.edge 0 = {x}) :
    Track A p r.edge := by
  have hx := run_edge A r h
  obtain ⟨U,⟨a,h0⟩,_⟩ := existsUnique_track A hp hx
  rwa [run_eq_track a h0 hx r h]

variable [Countable M] [DecidableEq (Point A p)] {c : A.order.Cofinal} {hp : MarkedPath p}
  (φ : Iso (system (l := A) c hp) (system (l := A) c hp))

/-- No condition on the induced survivor automorphism is needed in the finite case. -/
theorem lift_finite (d : DiesAt p x i) (e : DiesAt p y i) :
    ∃ g : M ≃[lang] M, g x = y ∧ ∀ r t : Run p, φ (point A r) = point A t ↔
      ∃ j, Transport.mapSet g (r.edge j) = t.edge j := by
  obtain ⟨U,V,a,b,hx,hy,⟨f⟩,_,_⟩ := d.matching_histories A hp e
  refine lift a b hx hy f φ (BlockMatch.empty _ _) ?_ Fin.elim0 Fin.elim0
    (fun j => j.elim0) (fun j => j.elim0) ⟨i+1,fun j hj => ?_⟩
  · rintro _ _ ⟨j,_,_⟩
    exact j.elim0
  have u := not_nonempty_iff_eq_empty.mp (mt (d.track_live_iff a hx j).mp (by omega))
  have v := not_nonempty_iff_eq_empty.mp (mt (e.track_live_iff b hy j).mp (by omega))
  have em : (univ : Finset (Fin 0)) = ∅ := eq_empty_iff_forall_notMem.mpr fun j => j.elim0
  have nil : supportAt (univ.image (Fin.elim0 : Fin 0 → Run p)) j = ∅ := by
    rw [em]
    simp [supportAt]
  exact ⟨nil.trans u.symm,nil.trans v.symm,fun j => j.elim0⟩

/-- A survivor orbit match can be lifted for the specified representatives,
even if several distinct histories have merged into the same point. -/
theorem lift_survivor (r t : Run p) (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    (hit : φ (point A r) = point A t) :
    ∃ g : M ≃[lang] M, g x = y ∧ ∀ r t : Run p, φ (point A r) = point A t ↔
      ∃ j, Transport.mapSet g (r.edge j) = t.edge j := by
  have a := run_track A hp r hx
  have b := run_track A hp t hy
  obtain ⟨f⟩ := (matching_supports_iff a b (run_edge A r hx) (run_edge A t hy) hx hy).mpr
    (.inr ⟨⟨r,hx⟩,t,hy⟩)
  let s := system (l := A) c hp
  let u : Fin 1 ↪ Point A p := ⟨fun _ => point A r,fun i j _ => Subsingleton.elim i j⟩
  have eq : univ.map u = {point A r} := by
    ext z
    simp
    rfl
  let m : BlockMatch s s := ⟨1,u,u.trans φ.toEquiv.toEmbedding,
    by rw [eq]; exact LinearLabels.singleton_part _ _,
    fun B => by rw [← map_map]; exact φ.part _,
    fun B => by rw [← map_map]; exact φ.grade _,
    fun B i => by rw [← map_map]; exact φ.row _ _⟩
  have along : Along φ m := by
    rintro _ _ ⟨i,rfl,rfl⟩
    rfl
  refine lift a b hx hy f φ m along (fun _ => r) (fun _ => t)
    (fun _ => rfl) (fun _ => hit.symm) ⟨0,fun i _ => ?_⟩
  refine ⟨?_,?_,fun _ => ⟨rfl,rfl⟩⟩ <;> simp [supportAt,m]

end VCSimpler.FO.Auxiliary.LevelOneOrbit
