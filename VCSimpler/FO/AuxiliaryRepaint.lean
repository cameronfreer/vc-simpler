module

public import VCSimpler.FO.AuxiliaryMarking
public import VCSimpler.FO.AuxiliaryScheduledBuild
public import VCSimpler.FO.AuxiliaryCofinal
public import VCSimpler.FO.AuxiliaryLower

/-! # Marking the balls along a scheduled path

Repainting alters only the unary marks. In particular the truth of any
row or map and the actual sets of vertices representing edges are fixed.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language Finset Remarking UnsignedCode Survival
open Construction.Paint

variable {M : Type} [lang.Structure M] {l : Laws M} {p : ℕ → M}

theorem Laws.reduct (L : Laws M) : Construction.ReductLaws M :=
  ⟨L.order,L.nodes,L.weights,L.typing,L.tables,L.maps,L.mapWeights,L.blocks,L.extend,
    fun i => (L.marks.nonempty i).imp fun _ a => L.marks.typed _ _ a⟩

namespace Repaint

def balls (l : Laws M) (p : ℕ → M) (i : ℕ) (x : M) := Node i x ∧ Close l.order i (p i) x

theorem marks (node : ∀ i, Node i (p i)) (par : ∀ i, Parent i (p (i+1)) (p i)) :
    @MarkLaws M (model (balls l p)) := by
  apply @MarkLaws.mk M (model (balls l p)) <;> simp only [marked,Node,Construction.Paint.sort,threshold]
  · exact fun _ _ h => h.1
  · exact fun i => ⟨_,node i,.inl rfl⟩
  · intro i x y hx hy
    constructor
    · intro h
      rcases (hx.2.symm l.nodes).trans h.2 l.nodes with eq | ⟨z,hz,e⟩
      · exact .inl eq
      · exact .inr ⟨_,z,l.order.threshold_value _,hz,e⟩
    · intro h
      refine ⟨hy,hx.2.trans ?_ l.nodes⟩
      rcases h with e | ⟨t,z,ht,v,b⟩
      · exact .inl e
      · rw [(l.order.threshold_iff _ _).mp ht] at b
        exact .inr ⟨z,v,b⟩
  · intro i x y hx xy
    refine ⟨(l.nodes.parent_typed _ _ _ xy).2,?_⟩
    rcases hx.2.parent_strict l.nodes (par i) xy with e | ⟨t,sim,lt⟩
    · exact .inl e
    · exact .inr ⟨t,sim,.inr lt⟩

theorem laws (node : ∀ i, Node i (p i)) (par : ∀ i, Parent i (p (i+1)) (p i)) :
    @Laws M (model (balls l p)) :=
  let c := balls l p
  let d := l.reduct
  @Laws.mk M (model c)
    (@LocalLaws.mk M (model c) (order c d) (nodes c d) (marks node par)
      (weights c d) (typing c d) (tables c d) (maps c d))
    (mapWeights c d) (blocks c d) (extension c d)

section
variable {C : ℕ → M → Prop} (L : @Laws M (model C))

theorem newOrd (L : @Laws M (model C)) : @OrderLaws M (model C) :=
  @LocalLaws.order M (model C) (@Laws.toLocalLaws M (model C) L)

theorem same (i : ℕ) : @OrderLaws.value M (model C) (newOrd L) i = l.order.value i :=
  ((@OrderLaws.threshold_iff M (model C) (newOrd L) i _).mp
    ((threshold C i _).mpr (l.order.threshold_value _))).symm

theorem cofinal (h : l.order.Cofinal) : @OrderLaws.Cofinal M (model C) (newOrd L) := by
  intro x hx
  obtain ⟨i,hi⟩ := h x ((Construction.Paint.sort _ .order _).mp hx)
  exact ⟨i,by rw [same (l := l) L]; exact hi⟩

variable [DecidableEq M]

theorem move {n : ℕ} [NeZero n] (z : M) (a b : Finset M) :
    @Moves M (model C) _ n _ z a b ↔ Moves n z a b := by
  simp only [Moves,DefinedTransfer,transfer_eq]

def block {n d : ℕ} [NeZero n] {D : Data (Fin d)} (F : PathStep.Block l n D) :
    @PathStep.Block M (model C) _ d L n _ D := by
  refine @PathStep.Block.mk M (model C) _ d L n _ D F.edge F.valid ?_ ?_
  · intro a sub
    rw [same (l := l) L]
    exact F.complete a sub
  · intro b a ha u v
    rw [same (l := l) L,same (l := l) L]
    exact F.read b a ha u v

end
open scoped Classical

set_option linter.concreteInstances false in
/-- Mark the selected path. Its survival system is the prescribed system,
since every level-one edge is tested at its scheduled step. -/
theorem realize (s : Unsigned.System ℕ) [lang.Structure ℕ] (L : Laws ℕ)
    (c : L.order.Cofinal) (p : ℕ → ℕ) (nd : ∀ i, Node i (p i))
    (par : ∀ i, Parent i (p (i+1)) (p i)) {d : ℕ → ℕ}
    (B : ∀ i, Fin (d i) ↪ ℕ)
    (F : ∀ i, PathStep.Block L (i+1) (Unsigned.enumerate s.data (B i)))
    (exhaust : ∀ x, ∃ i a, B i a = x)
    (step : ∀ i a, ∃ b, B (i+1) b = B i a ∧
      Moves (i+1) (p (i+1)) ((F i).edge a) ((F (i+1)).edge b))
    (check : ∀ i (a : ℕ → Finset ℕ), a 0 = {i} →
      (∀ j < i, Moves (j+1) (p (j+1)) (a j) (a (j+1))) →
      ∀ y, Moves (i+1) (p (i+1)) (a i) y → ∃ b, (F i).edge b = a i) :
    ∃ (M : Type) (_ : Countable M) (_ : lang.Structure M) (l : Laws M)
      (co : l.order.Cofinal) (q : ℕ → M) (h : MarkedPath q),
      Nonempty (Unsigned.System.Iso (Survival.system (l := l) co h) s) := by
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
  let _ := model C
  let Q := Scheduled.ofPath R p s B G exhaust ns id (fun x _ => ⟨x,rfl⟩) nc
  refine ⟨ℕ,inferInstance,inferInstance,R,co,p,hp,?_⟩
  have sameEq : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
    Subsingleton.elim _ _
  rw [sameEq]
  exact ⟨Q.iso co hp⟩

end Repaint

theorem realizesSystems : RealizesSystems := by
  intro s
  obtain ⟨I,L,c⟩ := cofinal_model
  obtain ⟨d,B,q,F,nd,par,exhaust,step,_,check⟩ := scheduledBuild L s
  exact Repaint.realize s L c q nd par B F exhaust step check

open Cardinal
open TriangleGraph (NatModel)

theorem graphTheory_count_ge : ℵ₁ ≤ #(NatModel.Types graphTheory) :=
  graphTheory_count_ge_of_realized (graphTheory_realizes realizesSystems)

end VCSimpler.FO.Auxiliary
