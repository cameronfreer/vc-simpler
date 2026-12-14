module

public import VCSimpler.FO.AuxiliaryPasteWeights

/-! # Height bound on the newly interpreted relations -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction.Paste.Read
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {A B M : Type} [lang.Structure A] [lang.Structure B] [lang.Structure M]
  {h k i n : ℕ} {f : A → M} {g : B → M} {top : M} {s : ℕ → M → M → M → Prop}
  (P : Read h k f g top s)
include P

theorem extra_level (v : Fin n → M) (r : UnsignedCode.Symbol) (e : extra f g top s v (tag r)) :
    r.1 ≤ h ∧ Unmarked r.1 r.2 := by
  have bound (i) (t : UnsignedCode.Level) (a : extra f g top s v (levelTag i t)) :
      i < h ∧ t ≠ .marked := by
    cases t <;> try exact False.elim a
    · obtain ⟨x,y,u,_,hu,_⟩ := a
      exact ⟨(P.sim_height i x y u hu).trans_le P.le,by intro q; cases q⟩
    · obtain ⟨x,_,_,vx,_,_⟩ := a
      exact ⟨P.vertLevel i x ((P.vert _ _).mpr vx),by intro q; cases q⟩
  match r with
  | ⟨0,_⟩ => exact ⟨Nat.zero_le _,trivial⟩
  | ⟨1,t⟩ => exact bound 0 t e
  | ⟨j+2,.inl t⟩ =>
    obtain ⟨l,ne⟩ := bound (j+1) t e
    exact ⟨l,fun h => ne (Sum.inl.inj h)⟩
  | ⟨_+2,.inr .parent⟩ => exact False.elim e
  | ⟨j+2,.inr .transport⟩ =>
    obtain ⟨_,z,_,hz,_⟩ := e
    have l : j+1 < h := by
      rcases hz.1 with ⟨a,_,ha⟩ | ⟨b,_,hb⟩
      · exact P.left.node _ _ ha
      · exact (P.right.node _ _ hb).trans_le P.le
    exact ⟨l,by intro e; cases e⟩

theorem supported (r : lang.Relations n) (v : Fin n → M) (t : RelMap r v) :
    ⟨n,r⟩ ∈ unmarkedSymbols h := by
  rcases (P.raw r v).mp t with ⟨_,_,l⟩|⟨_,_,d⟩|ext
  · exact P.left.supported _ _ l
  · have b := (mem_unmarkedSymbols k _).mp (P.right.supported _ _ d)
    exact (mem_unmarkedSymbols h _).mpr ⟨b.1.trans P.le,b.2⟩
  · exact (mem_unmarkedSymbols h _).mpr (P.extra_level v r.val ext)

theorem good (nodes : NodeLaws M) (maps : ∀ (n : ℕ) [NeZero n], n < h → MapLaws n M)
    (transfers : ∀ n [NeZero n], n < h → ∀ z a y, DefinedTransfer n z a y →
      (z ∈ Set.range f ∧ Set.range a ⊆ Set.range f) ∨
        (n < k ∧ z ∈ Set.range g ∧ Set.range a ⊆ Set.range g)) :
    Good h M := by
  have frame : Frame h M := ⟨P.order,nodes,P.weights,P.typing,maps,P.thresholdBound⟩
  have glue : Gluing h k f g top :=
    ⟨frame,P.le,P.leftPiece,P.rightPiece,P.maximal,P.heavy,P.vertex,P.mixed,transfers⟩
  exact ⟨glue.finite,P.retained,P.supported⟩

end VCSimpler.FO.Auxiliary.Construction.Paste.Read
