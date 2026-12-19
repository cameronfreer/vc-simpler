module

public import VCSimpler.FO.FaceUnionSystem
public import VCSimpler.FO.FaceUnionPasting

/-! # Tracing proper parts of a stored completion to a smaller face -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset Completion FaceCompletion

variable {G J : Type} [DecidableEq G] [LinearOrder J] {s : Finset G}
  {F : Finset G → Patch (Finset G × ℕ) J}

/-- The old points of each proper part form its boundary parent.
That parent is proper, so the pasting places it in a single smaller face. -/
theorem growth_older (a : Pasting s.ssubsets F)
    (d : Cover a.T a.I a.f (a.mark ∘ a.f))
    {Q} {k : Keep d.pieces.stage Q} {g : Fin Q.n ↪ Finset G × ℕ}
    {U H} {c : Layout Q g U H} (grow : Growth d.layout c k) (hist : Built k)
    {p : Patch (Finset G × ℕ) J} (points : p.pts = univ.map g)
    (copy : enumerate p.T.data g = c.block)
    (old : ∀ x ∈ a.T.carrier a.I, x.1 ⊂ s)
    (fresh : ∀ y ∉ univ.map k.f, (g y).1 = s) : Older s p F := by
  intro _ A part lt
  rw [points] at lt
  obtain ⟨E,_,rfl⟩ := subset_map_iff.mp lt.1
  have small := card_lt_card lt
  rw [card_map,card_map,card_univ,Fintype.card_fin] at small
  have pe : c.block.part E := by rw [← copy]; exact part
  have parent : ∃ B : Finset (Fin a.n), d.layout.block.part B ∧ B.card < a.n ∧
      B.map a.f = E.map g ∩ a.T.carrier a.I := grow.parent hist pe small
  obtain ⟨B,pb,sm,eq⟩ := parent
  have trace : (E.map g).filter (fun x => x.1 ≠ s) = B.map a.f := by
    rw [eq]
    ext x
    rw [mem_filter,mem_inter]
    refine and_congr_right fun hx => ⟨?_,fun h => (Finset.ssubset_iff_subset_ne.mp (old x h)).2⟩
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    intro ne
    have hy : y ∈ univ.map k.f := by_contra fun out => ne (fresh y out)
    have mem := (mem_map' g).mpr hy
    rw [map_map,grow.points] at mem
    rw [← d.points]
    exact mem
  rw [trace]
  rw [d.layout.preserves.parts] at pb
  change a.T.data.part (B.map a.f) at pb
  rcases (a.parts _).mp pb with whole | ⟨t,ht,sub,hp⟩
  · rw [← a.points] at whole
    have size := congrArg Finset.card whole
    rw [card_map,card_map,card_univ,Fintype.card_fin] at size
    exact (sm.ne size).elim
  · exact ⟨t,mem_ssubsets.mp ht,sub,hp⟩

end VCSimpler.FO.Unsigned.FaceBoundary
