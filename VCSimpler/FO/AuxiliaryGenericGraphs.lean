module

public import VCSimpler.FO.AuxiliaryRepaint
public import VCSimpler.FO.UnsignedReduct
public import VCSimpler.FO.AuxiliaryCutFinish

/-! # Natural-number graph models for countable linear orders -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.GenericGraphs

open FirstOrder FirstOrder.Language Finset
open scoped Classical
open Unsigned.System Unsigned.System.LinearLabels
open TriangleGraph (NatModel)

open Survival

variable {X Y Z : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  {s : Unsigned.System X} {t : Unsigned.System Y} {u : Unsigned.System Z}

def compose (e : Iso s t) (f : Iso t u) : Iso s u where
  toEquiv := e.toEquiv.trans f.toEquiv
  part B := by
    have h := (e.part B).trans (f.part _)
    rw [map_map] at h
    exact h
  grade B := by
    have h := (f.grade _).trans (e.grade B)
    rw [map_map] at h
    exact h
  row B x := by
    have h := (f.row _ _).trans (e.row B x)
    rw [map_map] at h
    exact h

omit [DecidableEq X] [DecidableEq Y] in
private theorem undo (f : X ≃ Y) (B : Finset Y) :
    (B.map f.symm.toEmbedding).map f.toEmbedding = B := by
  ext
  simp only [mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

def inverse (e : Iso s t) : Iso t s where
  toEquiv := e.toEquiv.symm
  part B := by
    simpa [undo] using (e.part (B.map e.toEquiv.symm.toEmbedding)).symm
  grade B := by
    simpa [undo] using (e.grade (B.map e.toEquiv.symm.toEmbedding)).symm
  row B x := by
    simpa [undo] using (e.row (B.map e.toEquiv.symm.toEmbedding) (e.toEquiv.symm x)).symm

/-- All elements are named and the chosen path realizes the prescribed system. -/
def Named (M : Type) [lang.Structure M] (s : Unsigned.System ℕ) : Prop :=
  (∀ x : M, ∃ a, InSort a x) ∧
  ∃ (l : Laws M) (c : l.order.Cofinal) (p : ℕ → M) (h : MarkedPath p),
    Nonempty (Iso (system (l := l) c h) s)

set_option linter.concreteInstances false in
open Repaint Construction.Paint in
theorem repaint [lang.Structure ℕ] (L : Laws ℕ) (c : L.order.Cofinal)
    (named : ∀ x : ℕ, ∃ a, InSort a x) (s : Unsigned.System ℕ) :
    ∃ _ : lang.Structure ℕ, Named ℕ s := by
  obtain ⟨d,B,p,F,nd,par,exhaust,step,_,check⟩ := scheduledBuild L s
  let C := balls L p
  have R := laws (l := L) nd par
  have co := cofinal (l := L) R c
  have hp : @MarkedPath ℕ (model C) p :=
    @MarkedPath.mk ℕ (model C) p (fun i => (marked C _ _).mpr ⟨nd i,.inl rfl⟩) par
  let G := fun i => block R (F i)
  have ns : ∀ i a, ∃ b, B (i+1) b = B i a ∧
      @Moves ℕ (model C) _ (i+1) _ (p (i+1)) ((F i).edge a) ((F (i+1)).edge b) := by
    intro i a
    obtain ⟨b,h,e⟩ := step i a
    exact ⟨b,h,(move (C := C) _ _ _).mpr e⟩
  have nc : ∀ i (a : ℕ → Finset ℕ), a 0 = {i} →
      (∀ j < i, @Moves ℕ (model C) _ (j+1) _ (p (j+1)) (a j) (a (j+1))) →
      ∀ y, @Moves ℕ (model C) _ (i+1) _ (p (i+1)) (a i) y → ∃ b, (F i).edge b = a i := by
    intro i a h t y hy
    exact check i a h (fun j hj => (move _ _ _).mp (t j hj)) y ((move _ _ _).mp hy)
  have names : ∀ x : ℕ, ∃ a, @InSort ℕ (model C) a x := fun x =>
    (named x).imp fun a h => (Construction.Paint.sort C a x).mpr h
  let _ := model C
  let Q := Scheduled.ofPath R p s B G exhaust ns id (fun x _ => ⟨x,rfl⟩) nc
  refine ⟨inferInstance,names,R,co,p,hp,?_⟩
  have sameEq : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
    Subsingleton.elim _ _
  rw [sameEq]
  exact ⟨Q.iso co hp⟩

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  {S T : Unsigned.System ℕ}

theorem Named.map (a : Named M S) (e : M ≃[lang] N) (K : Laws N) : Named N S := by
  obtain ⟨named,L,c,p,h,⟨u⟩⟩ := a
  have d := Transport.cofinal e (l := L.order) K.order c
  have k := Transport.path e h
  obtain ⟨f⟩ := Transport.system_isomorphic (L := L) (K := K) e c d h k
  refine ⟨?_,K,d,_,k,⟨compose (inverse f) u⟩⟩
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  obtain ⟨a,hx⟩ := named x
  have eq : e ∘ ![x] = ![e x] := by funext i; fin_cases i; rfl
  refine ⟨a,?_⟩
  unfold InSort
  rw [← eq,e.map_rel]
  exact hx

theorem Named.iso [Countable M] [Countable N] (a : Named M S) (b : Named N T)
    (f : Iso S T) : Nonempty (M ≃[lang] N) := by
  obtain ⟨m,L,c,p,h,⟨u⟩⟩ := a
  obtain ⟨n,K,d,q,k,⟨v⟩⟩ := b
  have empty {Z : Type} [lang.Structure Z] (all : ∀ x : Z, ∃ s, InSort s x) :
      {x : Z | ∀ s, ¬ InSort s x} = ∅ := by
    ext x
    obtain ⟨s,hs⟩ := all x
    exact iff_of_false (fun h => h s hs) id
  exact CutLift.Concrete.cutExtension.lifts L K c d h k (by simp [empty m,empty n])
    ⟨compose (compose u f) (inverse v)⟩

def Realizes (G : NatModel graphTheory) (S : Unsigned.System ℕ) : Prop :=
  letI := TriangleGraph.T2.decode lang G.graph
  Named {x // TriangleGraph.Owner G.graph x} S

theorem Named.present [Countable M] (a : Named M S) :
    ∃ G : NatModel graphTheory, Realizes G S := by
  have sm : M ⊨ theory := (model_iff M).mpr a.2.choose
  let := infinite M sm
  obtain ⟨G,pr,g⟩ := TriangleGraph.present_model theory M sm
  obtain ⟨H,iso⟩ := graphTheory_on_nat G g
  let := TriangleGraph.T2.decode lang G
  let := TriangleGraph.T2.decode lang H.graph
  obtain ⟨e⟩ := present_iso pr
  obtain ⟨f⟩ := (graph_iso_iff G H.graph g H.satisfies).mp iso
  exact ⟨H,a.map (f.comp e) ((model_iff _).mp
    (TriangleGraph.decode_model theory H.graph H.satisfies).1)⟩

theorem Realizes.iso {G H : NatModel graphTheory} (a : Realizes G S) (b : Realizes H T)
    (f : Iso S T) : Nonempty (G.graph ≃g H.graph) := by
  let := TriangleGraph.T2.decode lang G.graph
  let := TriangleGraph.T2.decode lang H.graph
  exact (graph_iso_iff _ _ G.satisfies H.satisfies).mpr (Named.iso a b f)

theorem Realizes.infinite {G : NatModel graphTheory} (a : Realizes G S)
    {α : Ordinal.{0}} (h : S.IsHeight α) : InfiniteSystemAt G.graph α := by
  let := TriangleGraph.T2.decode lang G.graph
  obtain ⟨_,L,c,p,hp,⟨u⟩⟩ := a
  exact ⟨L,c,p,hp,Infinite.of_injective u.toEquiv.symm u.toEquiv.symm.injective,
    (u.isHeight_iff α).mp h⟩

/-- The choice of cofinal model precedes the choice of system. -/
theorem realize : ∀ S : Unsigned.System ℕ, ∃ G : NatModel graphTheory, Realizes G S := by
  obtain ⟨I,L,c,named⟩ := cofinal_model_named
  intro S
  obtain ⟨K,h⟩ := repaint L c named S
  exact @Named.present ℕ K S inferInstance h

noncomputable section

variable (J I : Type) [LinearOrder J] [Countable J] [LinearOrder I] [Countable I]

def limitSystem : Unsigned.System ℕ := (Unsigned.LabelLift.generic J).choose

theorem generic : ∃ a : ℕ → Mark J, Generic (limitSystem J) a :=
  (Unsigned.LabelLift.generic J).choose_spec

def graph : NatModel graphTheory := (realize (limitSystem J)).choose

theorem realization : Realizes (graph J) (limitSystem J) :=
  (realize (limitSystem J)).choose_spec

theorem infiniteSystem : InfiniteSystemAt (graph J).graph (w J) :=
  (realization J).infinite (generic J).choose_spec.isHeight

theorem height : GraphHeight (graph J).graph (w J) :=
  (infiniteSystem J).graphHeight

theorem iso_iff : Nonempty ((graph J).graph ≃g (graph I).graph) ↔ w J = w I := by
  constructor
  · rintro ⟨e⟩
    exact ((height J).map e (graph J).satisfies (graph I).satisfies).unique (height I)
  · intro h
    obtain ⟨f⟩ := (generic J).choose_spec.iso_of_w_eq (generic I).choose_spec h
    exact (realization J).iso (realization I) f

end


end VCSimpler.FO.Auxiliary.GenericGraphs
