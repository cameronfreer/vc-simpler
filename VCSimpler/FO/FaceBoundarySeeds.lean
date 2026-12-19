module

public import VCSimpler.FO.FaceBoundarySize
public import VCSimpler.FO.FaceFamily

/-! # Generator cells after boundary growth -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset UnsignedCode System.LinearLabels SupportGrade Completion FaceCompletion
open scoped Classical
noncomputable section

variable {G X Y J : Type} [DecidableEq Y] [LinearOrder J]
  {P Q : Stage J} {T U : Diagram ℕ Y} {I H : Finset ℕ}
  {f : Fin P.n ↪ Y} {g : Fin Q.n ↪ Y} {k : Keep P Q}
  {b : Layout P f T I} {c : Layout Q g U H} {j : ℕ} {y : Y}
  {s : Finset G} {seed : G → Y}

/-- The old index still represents the same point, at the position
specified by the inclusion of the original stage. -/
theorem growth_seed (grow : Growth b c k) (hj : j ∈ I)
    (pred : T.pred j = ∅) (cell : T.cell j = {y}) :
    j ∈ H ∧ U.pred j = ∅ ∧ U.cell j = {y} ∧
      ∃ x : Fin P.n, f x = y ∧ g (k.f x) = y := by
  have hy : y ∈ univ.map f := by
    rw [b.cover]
    exact T.cell_sub hj (by rw [cell]; exact mem_singleton_self _)
  obtain ⟨x,_,hx⟩ := mem_map.mp hy
  exact ⟨grow.sub hj,(grow.pred j hj).symm.trans pred,(grow.cells j hj).symm.trans cell,
    x,hx,(DFunLike.congr_fun grow.points x).trans hx⟩

/-- The simultaneous block and the distinguished generators use exactly
the same placement, including after padding. -/
theorem growth_seeds (grow : Growth b c k)
    (seeds : ∀ z ∈ s, ∃ j ∈ I, T.pred j = ∅ ∧ T.cell j = {seed z}) :
    U.Ideal H ∧ univ.map g = U.carrier H ∧
    (∀ B, c.block.grade B = U.grade H (B.map g)) ∧
    ∀ z ∈ s, ∃ j ∈ H, U.pred j = ∅ ∧
      ∃ x, U.cell j = {g x} ∧ g x = seed z := by
  refine ⟨c.ideal,c.cover,fun _ => rfl,?_⟩
  intro z hz
  obtain ⟨i,hi,p,d⟩ := seeds z hz
  obtain ⟨mem,pr,cell,x,_,eq⟩ := growth_seed grow hi p d
  exact ⟨i,mem,pr,k.f x,by rw [eq,cell],eq⟩

variable {F : FaceFamily G X} {gen : G ↪ X}

/-- The witness required by FaceFamily.Ambient at s. The family may
enumerate the completed face differently. Only the generator positions
need to be identified with points of the global family. -/
theorem growth_ambient (grow : Growth b c k)
    (seeds : ∀ z ∈ s, ∃ j ∈ I, T.pred j = ∅ ∧ T.cell j = {seed z})
    (e : Fin (F.size s) ↪ Fin Q.n) (onto : univ.map e = univ)
    (block : F.block s = enumerate c.block e)
    (positions : ∀ z ∈ s, ∀ x, g (e x) = seed z → F.pos s x = gen z) :
    ∃ (Y ι : Type) (_ : DecidableEq Y) (_ : DecidableEq ι) (D : Diagram ι Y)
      (I : Finset ι) (f : Fin (F.size s) ↪ Y),
      D.Ideal I ∧ univ.map f = D.carrier I ∧
      (∀ B, (F.block s).grade B = D.grade I (B.map f)) ∧
      ∀ z ∈ s, ∃ j ∈ I, D.pred j = ∅ ∧
        ∃ x, D.cell j = {f x} ∧ F.pos s x = gen z := by
  obtain ⟨ideal,cover,grades,cells⟩ := growth_seeds grow seeds
  refine ⟨Y,ℕ,inferInstance,inferInstance,U,H,e.trans g,ideal,?_,?_,?_⟩
  · rw [← map_map,onto,cover]
  · intro B
    rw [block,← map_map]
    exact grades (B.map e)
  intro z hz
  obtain ⟨i,hi,p,x,d,eq⟩ := cells z hz
  obtain ⟨a,_,rfl⟩ := mem_map.mp (show x ∈ univ.map e by rw [onto]; exact mem_univ _)
  exact ⟨i,hi,p,a,d,positions z hz a eq⟩

/-- Direct specialization to the growth returned by Cover.finish_size.
The seeds are stated on the input diagram, before its table is replaced. -/
theorem Cover.ambient {n : ℕ} {u : Fin n ↪ Y} {l : Fin n → Mark J}
    (d : Cover T I u l) {v : Keep d.pieces.stage Q} (grow : Growth d.layout c v)
    (seeds : ∀ z ∈ s, ∃ j ∈ I, T.pred j = ∅ ∧ T.cell j = {seed z})
    (e : Fin (F.size s) ↪ Fin Q.n) (onto : univ.map e = univ)
    (block : F.block s = enumerate c.block e)
    (positions : ∀ z ∈ s, ∀ x, g (e x) = seed z → F.pos s x = gen z) :
    ∃ (Y ι : Type) (_ : DecidableEq Y) (_ : DecidableEq ι) (D : Diagram ι Y)
      (I : Finset ι) (f : Fin (F.size s) ↪ Y),
      D.Ideal I ∧ univ.map f = D.carrier I ∧
      (∀ B, (F.block s).grade B = D.grade I (B.map f)) ∧
      ∀ z ∈ s, ∃ j ∈ I, D.pred j = ∅ ∧
        ∃ x, D.cell j = {f x} ∧ F.pos s x = gen z :=
  growth_ambient grow seeds e onto block positions

end
end VCSimpler.FO.Unsigned.FaceBoundary
