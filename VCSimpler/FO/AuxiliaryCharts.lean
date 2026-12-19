module

public import VCSimpler.FO.AuxiliaryTail
public import VCSimpler.FO.UnsignedAtlas

/-! # Finite blocks in the quotient of the path

A finite family is read from the same list of runs at all sufficiently
late levels. In particular any two readings of intersecting families
can be compared at a single finite level.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset UnsignedCode

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {l : Laws M} {p : ℕ → M} {n : ℕ}

/-- A single reading of an enumerated block at a specified level. -/
def Reads (l : Laws M) (r : Fin n → Run p) (q : Data (Fin n)) (i : ℕ) : Prop :=
  ∃ W, ∃ d : DecodedBlock l.toLocalLaws (i+1) W,
    ∃ e : UnsignedCode.Embedding q d.p, Function.Surjective e ∧
      ∀ x, (d.edge (e x)).val = (r x).edge i

/-- Represent the points by fixed runs, and decode on a tail of the path. -/
def Chart (e : Fin n ↪ Point l p) (q : Data (Fin n)) : Prop :=
  Admissible q ∧ ∃ r : Fin n → Run p, (∀ x, point l (r x) = e x) ∧
    ∃ k, ∀ i ≥ k, Reads l r q i

namespace Tail

variable (t : Tail l p)

theorem reads {d : DecodedBlock l.toLocalLaws (t.k+1) (t.W t.k)}
    (r : Fin d.k → Run p) (hr : ∀ x, (r x).edge t.k = (d.edge x).val)
    (i : ℕ) (hi : t.k ≤ i) : Reads l r d.p i := by
  suffices ∃ D : DecodedBlock l.toLocalLaws (i+1) (t.W i),
      ∃ e : UnsignedCode.Embedding d.p D.p, Function.Surjective e ∧
        ∀ x, (D.edge (e x)).val = (r x).edge i from ⟨t.W i,this⟩
  induction i,hi using Nat.le_induction with
  | base =>
    exact ⟨d,UnsignedCode.Embedding.refl _ d.admissible.laws.whole,
      fun x => ⟨x,rfl⟩,fun x => (hr x).symm⟩
  | succ i hi ih =>
    obtain ⟨D,e,sur,read⟩ := ih
    let E := t.decode (i+1) (Nat.le_succ_of_le hi)
    let m := t.stable i hi
    refine ⟨E,e.trans (m.blockMap D E),(m.blockMap_surjective D E).comp sur,?_⟩
    intro x
    have h := m.blockMap_moves D E (e x)
    rw [read] at h
    exact Moves.unique l h ((r x).follows i (Nat.zero_le i))

/-- Enumerate every edge in the first stable block by its limit point.
The enumeration is injective because the later maps are injective. -/
theorem realize (onto : Onto l) (path : MarkedPath p)
    (d : DecodedBlock l.toLocalLaws (t.k+1) (t.W t.k)) :
    ∃ e : Fin d.k ↪ Point l p, Chart e d.p ∧
      ∀ s : Run p, t.Has t.k (s.edge t.k) → point l s ∈ univ.map e := by
  choose r hr using fun x => t.exists_run onto path le_rfl (d.edge x)
  have mem (x) : t.Has t.k ((r x).edge t.k) := hr x ▸ (d.edge x).property
  have inj : Function.Injective (fun x => point l (r x)) := by
    intro x y eq
    have h := (t.equal_at le_rfl (mem x) (mem y)).mp eq
    rw [hr,hr] at h
    exact d.edge.injective (Subtype.ext h)
  refine ⟨⟨_,inj⟩,⟨d.admissible,r,fun _ => rfl,t.k,t.reads (d := d) r hr⟩,?_⟩
  intro s hs
  obtain ⟨x,eq⟩ := d.edge.surjective ⟨_,hs⟩
  exact mem_map.mpr ⟨x,mem_univ _,(t.equal_at le_rfl (mem x) hs).mpr
    ((hr x).trans (congrArg Subtype.val eq))⟩

end Tail

theorem chart_cover (cofinal : l.order.Cofinal) (onto : Onto l) (path : MarkedPath p)
    (B : Finset (Point l p)) :
    ∃ n, ∃ (e : Fin n ↪ Point l p) (q : Data (Fin n)), Chart e q ∧ B ⊆ univ.map e := by
  classical
  let r (x : Point l p) : Run p := Quotient.out x
  obtain ⟨W,_,h,k,hk⟩ := cover_runs l cofinal (B.image r)
  let t : Tail l p := ⟨W,k,fun i hi => (hk i hi).some⟩
  obtain ⟨e,c,mem⟩ := t.realize onto path (t.decode t.k le_rfl)
  refine ⟨_,e,_,c,?_⟩
  intro x hx
  exact (show point l (r x) = x from Quotient.out_eq x) ▸
    mem (r x) (h _ (mem_image_of_mem r hx) _)

end VCSimpler.FO.Auxiliary.Survival
