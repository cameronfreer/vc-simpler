module

public import VCSimpler.FO.ReadCutTail
public import VCSimpler.FO.AuxiliaryCutLiftConcreteMatch
import Mathlib.Logic.Equiv.Fintype

/-! # A concrete cut from a pointed diagram and its induced survivor match

The block keeps the prescribed enumeration. The top bijection is the
restriction of the given diagram map, including its action inside each edge.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead.Match

open FirstOrder Finset Survival Survival.StableMatch Unsigned.System CutLift.Concrete
open scoped Classical

variable {M N α : Type} [lang.Structure M] [lang.Structure N]
  {p : ℕ → M} {q : ℕ → N} {i k : ℕ} {a : α → M} {b : α → N}
  {A : Laws M} {B : Laws N} [DecidableEq M] [DecidableEq N]
  {F : Finset (Run p)} {G : Finset (Run q)} {m : Match p q i a b}

/-- Restrict the diagram equivalence to the unions of paired edges. -/
private theorem top_of_links {r : Fin k → Run p} {t : Fin k → Run q}
    (links : ∀ x, m.Links (edges r i x) (edges t i x)) :
    ∃ f : ↥(places r i) ≃ ↥(places t i), Carries (edges r i) (edges t i) f ∧
      ∀ x : generated p i a, ∀ hx : x.val ∈ places r i, m.map x = (f ⟨x.val,hx⟩).val := by
  have left : (places r i : Set M) ⊆ generated p i a := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact (links j).left hj
  let v : ↥(places r i) → generated p i a := fun x => ⟨x.val,left x.property⟩
  have maps (x : places r i) : m.map (v x) ∈ places t i := by
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp x.property
    exact mem_biUnion.mpr ⟨j,hj,((links j).mem (v x)).mp hx⟩
  let f : ↥(places r i) → ↥(places t i) := fun x => ⟨_,maps x⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      have eq := congrArg Subtype.val h
      have hv : v x = v y := m.diagram_match.1 eq
      have hv' := congrArg Subtype.val hv
      exact Subtype.ext hv'
    · intro y
      obtain ⟨j,hj,hy⟩ := mem_biUnion.mp y.property
      obtain ⟨x,hx⟩ := (show y.val ∈ Set.range m.map by rw [m.range]; exact (links j).right hy)
      have h : x.val ∈ edges r i j := ((links j).mem x).mpr (by rwa [hx])
      exact ⟨⟨x.val,mem_biUnion.mpr ⟨j,hj,h⟩⟩,Subtype.ext hx⟩
  exact ⟨Equiv.ofBijective f bij,⟨fun j x => (links j).mem (v x)⟩,fun _ _ => rfl⟩

variable [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {co : A.order.Cofinal} {co' : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {d : BlockMatch (system co hp) (system co' hq)}
  {e : ThresholdIso A.order B.order}

private theorem representatives {w : Fin k ↪ Point A p}
    (h : univ.map w = F.image (point A)) :
    ∃ r : Fin k → Run p, (∀ x, r x ∈ F) ∧ ∀ x, point A (r x) = w x := by
  have mem (x) : w x ∈ F.image (point A) := by
    rw [← h]
    exact mem_map_of_mem _ (mem_univ _)
  choose r mr hr using fun x => mem_image.mp (mem x)
  exact ⟨r,mr,hr⟩

omit [DecidableEq M] [DecidableEq N] in
/-- Adjust a bijection of the unused elements to respect the finite tuple.
Repeated coordinates impose just one constraint, by the match's pair law. -/
theorem unused_equiv [Finite α] (m : Match p q i a b)
    (u : ↥(Exceptional.unused M) ≃ ↥(Exceptional.unused N)) :
    ∃ v : ↥(Exceptional.unused M) ≃ ↥(Exceptional.unused N),
      ∀ j (hj : a j ∈ Exceptional.unused M), (v ⟨a j,hj⟩).val = b j := by
  let I := {j // a j ∈ Exceptional.unused M}
  let x : I → Exceptional.unused M := fun j => ⟨a j,j.property⟩
  let y : I → Exceptional.unused N := fun j => ⟨b j,(m.unused j).mp j.property⟩
  choose t ht using fun z : Set.range x => z.property
  have inj : Function.Injective (y ∘ t) := by
    intro v w eq
    have h : x (t v) = x (t w) :=
      Subtype.ext ((m.pair _ _).mpr (congrArg Subtype.val eq))
    exact Subtype.ext ((ht v).symm.trans (h.trans (ht w)))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (u ∘ (Subtype.val : Set.range x → _)) (y ∘ t)
    (u.injective.comp Subtype.val_injective) inj
  refine ⟨u.trans σ,fun j hj => ?_⟩
  let l : I := ⟨j,hj⟩
  let z : Set.range x := ⟨x l,Set.mem_range_self l⟩
  have eq := congrArg Subtype.val (ht z)
  exact (congrArg Subtype.val (hσ z)).trans ((m.pair (t z) j).mp eq)

namespace Induces

/-- The induced block determines all of the cut data apart from the matching
predicate. The exact domain and graph let each specialization recover its view. -/
theorem core_exact (h : m.Induces d) (s : Suitable A p i a F) (t : Suitable B q i b G)
    (R : ℕ → (P : Set M) → (P → N) → Prop) (matched : R i (generated p i a) m.map) :
    ∃ C : Core A B co co' hp hq R, C.block = d ∧ C.height = i ∧
      C.dom = generated p i a ∧ ∀ x y, (∃ hx : x ∈ C.dom, C.map ⟨x,hx⟩ = y) ↔
        ∃ hx : x ∈ generated p i a, m.map ⟨x,hx⟩ = y := by
  have left : univ.map d.left = F.image (point A) := h.leftBlock s t
  have right : univ.map d.right = G.image (point B) := h.rightBlock s t
  obtain ⟨r,mr,hr⟩ := representatives left
  obtain ⟨z,mz,hz⟩ := representatives right
  have links (x) : m.Links (edges r i x) (edges z i x) := by
    obtain ⟨u,v,hu,hv,l⟩ := (h (d.left x) (d.right x)).mp ⟨x,rfl,rfl⟩
    have er := (s.point_iff (s.contains (mr x)) l.left).mp ((hr x).trans hu.symm)
    have ez := (t.point_iff (t.contains (mz x)) l.right).mp ((hz x).trans hv.symm)
    unfold edges
    rwa [er,ez]
  obtain ⟨f,carries,agrees⟩ := top_of_links links
  have sr := s.enumerate_runs left mr hr
  have tz := t.enumerate_runs right mz hz
  have table : Unsigned.enumerate (system co' hq).data d.right =
      Unsigned.enumerate (system co hp).data d.left := by
    unfold Unsigned.enumerate
    congr 1
    · exact funext fun W => propext (d.part W).symm
    · exact funext d.grade
    · exact funext fun W => funext (d.row W)
  let C : Core A B co co' hp hq R := {
    block := d, r := r, t := z, hr := hr, ht := hz
    height := i, dom := generated p i a, map := m.map
    left := sr.cut
    right := by rw [m.range]; exact tz.cut
    matched := matched
    stable := by
      intro j hj
      have L := (sr.later hj).realized co hp hr d.closed
      have R := (tz.later hj).realized co' hq hz ((d.part _).mp d.closed)
      rw [table] at R
      exact ⟨_,L,R⟩
    leftStep := sr.step, rightStep := tz.step
    top := f, carries := carries, agrees := agrees }
  exact ⟨C,rfl,rfl,rfl,fun _ _ => Iff.rfl⟩

/-- The cut uses exactly the original diagram at height `i`, with the
prescribed block on the nose, even for empty or repeated-edge families. -/
theorem cut_exact (h : m.Induces d) (s : Suitable A p i a F) (t : Suitable B q i b G)
    (exc : Exceptional.Match A B e i (generated p i a) m.map) :
    ∃ C : Cut A B co co' hp hq e, C.view.block = d ∧ C.height = i ∧
      C.dom = generated p i a ∧ ∀ x y, C.view.rel x y ↔
        ∃ hx : x ∈ generated p i a, m.map ⟨x,hx⟩ = y := by
  exact h.core_exact s t (Exceptional.Match A B e) exc

/-- The view of the concrete cut preserves all named coordinates. -/
theorem cut (h : m.Induces d) (s : Suitable A p i a F) (t : Suitable B q i b G)
    (exc : Exceptional.Match A B e i (generated p i a) m.map) :
    ∃ C : Cut A B co co' hp hq e, C.view.block = d ∧
      ∀ x, a x ∉ Exceptional.unused M → C.view.rel (a x) (b x) := by
  obtain ⟨C,block,_,_,rel⟩ := h.cut_exact s t exc
  exact ⟨C,block,fun x hx => (rel _ _).mpr ⟨coord_mem p i a x hx,m.coord x hx⟩⟩

/-- A concrete cut and a bijection on unused elements matching every coordinate. -/
theorem cut_full [Finite α] (h : m.Induces d) (s : Suitable A p i a F) (t : Suitable B q i b G)
    (exc : Exceptional.Match A B e i (generated p i a) m.map)
    (u : ↥(Exceptional.unused M) ≃ ↥(Exceptional.unused N)) :
    ∃ (C : Cut A B co co' hp hq e) (v : ↥(Exceptional.unused M) ≃ ↥(Exceptional.unused N)),
      C.view.block = d ∧ ∀ j, C.view.full v (a j) (b j) := by
  obtain ⟨C,block,rel⟩ := h.cut s t exc
  obtain ⟨v,free⟩ := m.unused_equiv u
  refine ⟨C,v,block,fun j => ?_⟩
  by_cases hj : a j ∈ Exceptional.unused M
  · exact .inr ⟨⟨a j,hj⟩,rfl,free j hj⟩
  · exact .inl (rel j hj)

/-- For two tuples in one model no extra unused-element data are needed. -/
theorem cut_self [Finite α] {b : α → M} {G : Finset (Run p)}
    {m : Match p p i a b} {d : BlockMatch (system co hp) (system co hp)}
    {e : ThresholdIso A.order A.order}
    (h : m.Induces d) (s : Suitable A p i a F) (t : Suitable A p i b G)
    (exc : Exceptional.Match A A e i (generated p i a) m.map) :
    ∃ (C : Cut A A co co hp hp e) (v : Equiv.Perm ↥(Exceptional.unused M)),
      C.view.block = d ∧ ∀ j, C.view.full v (a j) (b j) :=
  h.cut_full s t exc (Equiv.refl _)

end Induces

end VCSimpler.FO.Auxiliary.LabelRead.Match
