module

public import VCSimpler.FO.AuxiliaryStableMatch
public import VCSimpler.FO.UnsignedBackAndForth

/-! # Realizing a prescribed survivor match on every sufficiently late level -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival.StableMatch

open Finset UnsignedCode FirstOrder FirstOrder.Language
open scoped Classical

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  [DecidableEq M] [DecidableEq N] {A : Laws M} {B : Laws N}
  {p : ℕ → M} {q : ℕ → N} {k i : ℕ}

def edges (r : Fin k → Run p) (i : ℕ) (j : Fin k) := (r j).edge i

def places (r : Fin k → Run p) (i : ℕ) := univ.biUnion (edges r i)

theorem places_eq (r : Fin k → Run p) (i : ℕ) :
    places r i = supportAt (univ.image r) i := by
  rw [supportAt,image_biUnion]
  rfl
section

variable [DecidableEq (Point A p)] [DecidableEq (Point B q)]

/-- Restrict an ambient chart to any closed enumeration in the quotient.
The prescribed representatives need only be eventually equal to the chart's runs. -/
theorem eventually_realized (co : A.order.Cofinal) (path : MarkedPath p)
    {e : Fin k ↪ Point A p} (r : Fin k → Run p) (hr : ∀ x, point A (r x) = e x)
    (cl : (system (l := A) co path).data.part (univ.map e)) :
    ∃ j, ∀ i ≥ j, Realized A (i+1) (Unsigned.enumerate (system (l := A) co path).data e)
      (edges r i) (places r i) := by
  obtain ⟨m,g,P,c,u,ug⟩ := ((atlas (l := A) co path).subblock_iff e _).mp ⟨cl,rfl⟩
  change Chart g P at c
  obtain ⟨_,a,ha,b,read⟩ := c
  obtain ⟨d,eq⟩ := synchronize a r ha hr
  obtain ⟨W,_,inside,h,stable⟩ := cover_runs A co (univ.image r)
  refine ⟨max (max b d) h,fun i hi => ?_⟩
  obtain ⟨Z,D,v,_,hv⟩ := read i (by omega)
  have sub : places r i ⊆ W i := by
    apply biUnion_subset.mpr
    exact fun x hx => ((mem_edgesOn _).mp (inside _ (mem_image_of_mem r hx) i)).1
  obtain ⟨st⟩ := stable i (by omega)
  refine of_decoded (A := A) D (u.trans v) ?_ rfl
    (fun x hx => st.vert x (sub hx)) (fun x hx y hy => st.light x (sub hx) y (sub hy))
  intro x
  exact (hv (u x)).trans (eq i (by omega) (u x) x (DFunLike.congr_fun ug x))

private theorem same_table {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {s : Unsigned.System X} {t : Unsigned.System Y} (m : Unsigned.System.BlockMatch s t) :
    Unsigned.enumerate t.data m.right = Unsigned.enumerate s.data m.left := by
  have hp : (Unsigned.enumerate t.data m.right).part = (Unsigned.enumerate s.data m.left).part :=
    funext fun B => propext (m.part B).symm
  have hg : (Unsigned.enumerate t.data m.right).grade = (Unsigned.enumerate s.data m.left).grade :=
    funext m.grade
  have hr : (Unsigned.enumerate t.data m.right).row = (Unsigned.enumerate s.data m.left).row :=
    funext fun B => funext (m.row B)
  generalize Unsigned.enumerate t.data m.right = P at hp hg hr ⊢
  generalize Unsigned.enumerate s.data m.left = Q at hp hg hr ⊢
  cases P; cases Q
  dsimp only at hp hg hr
  cases hp; cases hg; cases hr; rfl

/-- The edge coordinates are those of the original match. The choices of
vertex permutation at the different levels are independent. -/
theorem onMatch (co : A.order.Cofinal) (co' : B.order.Cofinal)
    (path : MarkedPath p) (path' : MarkedPath q)
    (m : Unsigned.System.BlockMatch (system (l := A) co path) (system (l := B) co' path'))
    (r : Fin m.size → Run p) (t : Fin m.size → Run q)
    (hr : ∀ x, point A (r x) = m.left x) (ht : ∀ x, point B (t x) = m.right x) :
    ∃ j, ∀ i ≥ j, ∃ P : Data (Fin m.size),
      Realized A (i+1) P (edges r i) (places r i) ∧
      Realized B (i+1) P (edges t i) (places t i) ∧
      ∃ f : ↥(places r i) ≃ ↥(places t i), Carries (edges r i) (edges t i) f := by
  obtain ⟨a,ha⟩ := eventually_realized co path r hr m.closed
  obtain ⟨b,hb⟩ := eventually_realized co' path' t ht ((m.part _).mp m.closed)
  rw [same_table m] at hb
  refine ⟨max a b,fun i hi => ?_⟩
  exact ⟨_,ha i (by omega),hb i (by omega),vertices (ha i (by omega)) (hb i (by omega))⟩

end
/-- On surviving inputs every true transfer has a genuine edge as output.
This statement includes the case of a proposed undefined (constant) tuple. -/
theorem transfer_iff {P : Data (Fin k)} {r : Fin k → Run p} {U : Finset M}
    (h : Realized A (i+1) P (edges r i) U)
    (x : Fin (width (i+1)) → M) (sub : univ.image x ⊆ U)
    (y : Fin (width (i+2)) → M) :
    transfer (i+1) (p (i+1)) x y ↔
      ∃ j, univ.image x = edges r i j ∧ univ.image y = edges r (i+1) j := by
  constructor
  · intro tr
    obtain ⟨t,_,th,src,_⟩ := (A.maps (i+1)).typed _ _ _ tr
    have edge : Row (i+1) (fun _ => x) t t := src.1
    obtain ⟨b,hb,_⟩ := (h.read _ (fun _ => sub) t t).mp edge
    let j := b 0
    have hx : univ.image x = edges r i j := hb 0
    have mv := (r j).follows i (Nat.zero_le i)
    obtain ⟨a,z,d,ea,ez⟩ := mv
    have test := (r j).follows i (Nat.zero_le i) |>.listed A x z hx ez
    have valid : DefinedTransfer (i+1) (p (i+1)) x y := by
      refine ⟨tr,?_⟩
      intro bad
      obtain ⟨σ,eq⟩ := (A.maps (i+1)).unique _ _ _ _ tr test.1
      exact test.2 (by rw [eq,bad]; rfl)
    exact ⟨j,hx,Moves.unique A ⟨_,_,valid,rfl,rfl⟩
      (by rw [hx]; exact (r j).follows i (Nat.zero_le i))⟩
  · rintro ⟨j,hx,hy⟩
    exact ((r j).follows i (Nat.zero_le i) |>.listed A x y hx hy).1


/-- Compatibility of two independent vertex matches with S4. The second
level may contain a larger block, provided it still pairs the old edges. -/
theorem transfer_match {P : Data (Fin k)} {r : Fin k → Run p} {t : Fin k → Run q}
    {U W : Finset M} {V Z : Finset N} {f : ↥U ≃ ↥V} {g : ↥W ≃ ↥Z}
    (a : Realized A (i+1) P (edges r i) U) (b : Realized B (i+1) P (edges t i) V)
    (hf : Carries (edges r i) (edges t i) f)
    (hg : Carries (edges r (i+1)) (edges t (i+1)) g)
    (sw : ∀ j, edges r (i+1) j ⊆ W) (sz : ∀ j, edges t (i+1) j ⊆ Z)
    {x : Fin (width (i+1)) → M} {y : Fin (width (i+2)) → M}
    {x' : Fin (width (i+1)) → N} {y' : Fin (width (i+2)) → N}
    (hx : ∀ j, ∃ v : U, v.val = x j ∧ (f v).val = x' j)
    (hy : ∀ j, ∃ v : W, v.val = y j ∧ (g v).val = y' j) :
    transfer (i+1) (q (i+1)) x' y' ↔ transfer (i+1) (p (i+1)) x y := by
  have su : univ.image x ⊆ U := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    obtain ⟨v,e,_⟩ := hx j
    exact e ▸ v.property
  have sv : univ.image x' ⊆ V := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    obtain ⟨v,_,e⟩ := hx j
    exact e ▸ (f v).property
  rw [transfer_iff a _ su,transfer_iff b _ sv]
  exact exists_congr fun j => and_congr (hf.list j x x' hx (a.sub j) (b.sub j)).symm
    (hg.list j y y' hy (sw j) (sz j)).symm

end VCSimpler.FO.Auxiliary.Survival.StableMatch
