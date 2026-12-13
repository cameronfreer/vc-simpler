module

public import VCSimpler.Interlevel
public import VCSimpler.Probe
public import VCSimpler.LimitStamps

public import TauCeti.ModelTheory.BackAndForth.Equivalence

/-! # Exact Knight depth and uniqueness on a fixed carrier -/

@[expose] public section

namespace VCSimpler.Reading

open Coding TauCeti Ordinal

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]
  {l : M → Stamp} {k : N → Stamp} {n : ℕ} {a : Fin n → M} {b : Fin n → N}

private theorem pair (i : Fin n) {X : Type*} (s : Fin n → X) (z : X) :
    Fin.snoc s z ∘ ![i.castSucc,Fin.last n] = ![s i,z] := by
  funext j
  fin_cases j <;> simp

theorem Probe.transfer (i : Fin n)
    (step : ∀ x, ∃ y, SameAtomicType (L := chartLanguage) (Fin.snoc a x) (Fin.snoc b y) ∧ l x = k y)
    {t} (p : Probe l (a i) t) : Probe k (b i) t := by
  obtain ⟨x,P,top,hp,row⟩ := p
  obtain ⟨y,atp,eq⟩ := step x
  refine ⟨y,P,eq.symm.trans top,?_,row⟩
  have rel := atp.rel_iff P ![i.castSucc,Fin.last n]
  erw [pair i a x,pair i b y] at rel
  exact rel.mp hp

theorem stamps_of_depth (α : Ordinal.{0}) (u : Receiver α l) (v : Receiver α k)
    (h : BFEquiv (L := chartLanguage) α n a b) (i : Fin n) : l (a i) = k (b i) := by
  induction α using Ordinal.limitRecOn generalizing n l k with
  | zero =>
    have none (s : Stamp) : s.project 0 = none := by
      rcases s with _ | ⟨β,m⟩ <;> simp [Stamp.project]
    exact (u.1.visible _).symm.trans ((none _).trans ((none _).symm.trans (v.1.visible _)))
  | add_one α ih =>
    have u' := receiver_project u (Order.le_succ α)
    have v' := receiver_project v (Order.le_succ α)
    obtain ⟨old,forth,back⟩ := (BFEquiv.add_one α a b).mp h
    have eq : (l (a i)).project α = (k (b i)).project α := ih u' v' old i
    apply Stamp.successor_ext (u.1.visible _) (v.1.visible _) eq
    intro ha
    have hb := Stamp.project_eq_none.mp (eq.symm.trans (Stamp.project_eq_none.mpr ha))
    apply ENat.eq_of_forall_natCast_le_iff
    intro t
    rw [← probe_iff u ha,← probe_iff v hb]
    constructor
    · apply Probe.transfer i
      intro x
      obtain ⟨y,g⟩ := forth x
      refine ⟨y,BFEquiv.zero.mp (g.mono bot_le),?_⟩
      simpa using ih u' v' g (Fin.last n)
    · apply Probe.transfer i
      intro y
      obtain ⟨x,g⟩ := back y
      refine ⟨x,BFEquiv.zero.mp (g.symm.mono bot_le),?_⟩
      simpa using (ih u' v' g (Fin.last n)).symm
  | limit α hl ih =>
    obtain ⟨j,hj⟩ := Stamp.finite_visible hl (fun t : Bool => if t then l (a i) else k (b i))
      (fun t => by cases t <;> simp [u.1.visible,v.1.visible])
    have s : (l (a i)).project j = l (a i) := by simpa using hj true
    have t : (k (b i)).project j = k (b i) := by simpa using hj false
    exact s.symm.trans ((ih j j.property (receiver_project u j.property.le)
      (receiver_project v j.property.le) (h.mono j.property.le) i).trans t)

theorem receiver_unique {ξ : Ordinal.{0}} {r : M → Stamp}
    (u : Receiver ξ l) (v : Receiver ξ r) : l = r :=
  funext fun x => stamps_of_depth ξ u v (BFEquiv.refl ξ (fun _ : Fin 1 => x)) 0

theorem Match.depth (α : Ordinal.{0}) {l : M → Stamp} {k : N → Stamp}
    {n} {a : Fin n → M} {b : Fin n → N}
    (u : Receiver α l) (v : Receiver α k) (h : Match l k a b) :
    BFEquiv (L := chartLanguage) α n a b := by
  induction α using Ordinal.limitRecOn generalizing n l k with
  | zero => exact BFEquiv.zero.mpr (h.atomic u.1 v.1)
  | add_one α ih =>
    have u' := receiver_project u (Order.le_succ α)
    have v' := receiver_project v (Order.le_succ α)
    apply (BFEquiv.add_one α a b).mpr
    refine ⟨ih u' v' (h.project _),?_,?_⟩
    · intro x
      obtain ⟨y,hm⟩ := h.extend u v x
      exact ⟨y,ih u' v' hm⟩
    · intro y
      obtain ⟨x,hm⟩ := h.symm.extend v u y
      exact ⟨x,ih u' v' hm.symm⟩
  | limit α hl ih =>
    apply (BFEquiv.limit hl a b).mpr
    intro β hb
    have le := hb.le
    exact ih β hb (receiver_project u le) (receiver_project v le) (h.project _)

/-- On a closed tuple the depth test is precisely the labeled chart test. -/
theorem depth_iff {α : Ordinal.{0}} (u : Receiver α l) (v : Receiver α k)
    {C : Chart (Fin n) α} (occ : Occurs l C a) :
    BFEquiv (L := chartLanguage) α n a b ↔ Occurs k C b := by
  constructor
  · intro h
    have atom := BFEquiv.zero.mp (h.mono bot_le)
    exact ⟨(atom.rel_iff C.base id).mp occ.1,fun i => (stamps_of_depth α u v h i).symm.trans (occ.2 i)⟩
  · intro dst
    exact Match.depth α u v ⟨_,C.base,a,b,id,occ.1,dst.1,
      fun i => (occ.2 i).trans (dst.2 i).symm,rfl,rfl⟩

end VCSimpler.Reading
