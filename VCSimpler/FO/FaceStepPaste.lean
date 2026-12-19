module

public import VCSimpler.FO.FaceStepPlacement
public import VCSimpler.FO.FaceStepOrder
public import VCSimpler.FO.FaceStepSimilarity
public import VCSimpler.FO.FaceStepWeight
public import VCSimpler.FO.FaceStepMaps

/-! # The provisional S5 extension on a fixed order -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Construction Restriction
open UnsignedCode.ForRule (pack tableSymbol)
open Construction.Paste (Tag tag NewInput CommonInput)

noncomputable section
variable {A B M : Type} [lang.Structure A] [lang.Structure B] {k : ℕ}
  {f : A → M} {g : B → M}
  {I U X : Type} [Finite I] [Finite U] [Finite X] {q : ExtensionRequest I U X}
  {v : (U ⊕ X) ⊕ Unit → M}

namespace FixedOrder

theorem Fit.change {N : Type} (H : Fit k f g) (e : M ≃ N) :
    Fit k (e ∘ f) (e ∘ g) := by
  have mem {Y : Type} (v : Y → M) (x : M) :
      e x ∈ Set.range (e ∘ v) ↔ x ∈ Set.range v := by
    simp [Set.mem_range]
  refine ⟨H.right,e.injective.comp H.fi,e.injective.comp H.gi,?_,
    fun b hb => (mem _ _).mpr (H.orders b hb),
    fun b c hb hc => H.one b c ((mem _ _).not.mp hb) ((mem _ _).not.mp hc),?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [mem,mem]
    exact H.cover x
  · rw [show (e ∘ f) ⁻¹' Set.range (e ∘ g) = f ⁻¹' Set.range g from Set.ext fun x => mem g (f x)]
    exact H.closedL
  · rw [show (e ∘ g) ⁻¹' Set.range (e ∘ f) = g ⁻¹' Set.range f from Set.ext fun x => mem f (g x)]
    exact H.closedR
  · exact fun r hr a b eq => H.agree r hr a b (funext fun j => e.injective (congrFun eq j))

/-- Facts needed before editing weights across the two pieces. -/
structure Frame (f : A → M) (q : ExtensionRequest I U X)
    (v : (U ⊕ X) ⊕ Unit → M) [lang.Structure M] : Prop where
  inj : Function.Injective f
  left : ∀ {n} (r : lang.Relations n) (a : Fin n → A), RelMap r (f ∘ a) ↔ RelMap r a
  right : q.full.Matches v
  ord : OrderLaws M
  orders : ∀ x : M, InOrder x → x ∈ Set.range f
  nodes : NodeLaws M
  weights : WeightLaws M
  maps : ∀ n [NeZero n], MapLaws n M
  rows : RowsFromPieces f q v
  transfers : ∀ n [NeZero n], FromPieces n f q v

theorem paste (o : OrderLaws A) (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (legal : q.Legal MapBlockLaws) (H : letI := q.full.model; Fit q.height f v)
    (ran : Set.range f = {x | x ≠ v (.inr ())}) :
    ∃ _ : lang.Structure M, Frame f q v := by
  let _ := q.full.model
  let _ := model f v (f (o.value 0)) (mixed f v)
  have P : Read f v (f (o.value 0)) (mixed f v) := read
  let e : A ↪[lang] M :=
    { toEmbedding := ⟨f,H.fi⟩
      map_fun' := fun {_} r => nomatch r
      map_rel' := fun r a => P.left H.fi H.right H.agree r a }
  have left (h) : (diagram h (id : A → A)).Matches f :=
    ⟨H.fi,fun r a => e.map_rel r.val.2 a⟩
  have right := P.right H.gi H.agree
  have full : q.full.Matches v := by
    rwa [← eq_diagram legal.symbols q.full.matches_id] at right
  have O := step_order e v o H.right.laws.order H.gi H.orders P.sorts P.threshold P.lt
  have W := step_weights e v o old H.right right H.orders P.sorts
    (fun i a b t => (P.wt i a b t).trans or_assoc)
  have N := step_nodes e v old H.right right H.orders H.closedR H.closedL O P.sorts P.par P.sim
  have rows : RowsFromPieces f q v := fun _ _ a b c => (P.row a b c).mp
  have tr : TransferRule f q v O := P.transfer_rule O
  exact ⟨_,H.fi,fun r a => e.map_rel r a,full,O,step_order_range e v H.orders P.sorts,
    N,W,FaceWeight.maps old left ran legal full rows O tr,rows,tr.sides⟩

end FixedOrder
end
end VCSimpler.FO.Auxiliary.FaceWeight
