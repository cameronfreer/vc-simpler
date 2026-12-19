module

public import VCSimpler.FO.FaceSeedData
public import VCSimpler.FO.AuxiliarySystemIso
public import VCSimpler.FO.AuxiliaryScheduledPath
public import VCSimpler.FO.FacePathReadout

/-! # Following the seed inside a larger auxiliary structure

A witness added after the seed has an ordinal of birth. If a path
edge uses a new vertex, every output vertex must be older than some
input vertex. No uniform bound on the birth ordinals is needed.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.Survival FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section

variable {G X M : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)]
  [lang.Structure M] [DecidableEq M]

def Descends (p : ℕ → M) (U : Set M) (d : M → Ordinal.{0}) : Prop :=
  ∀ i A B, Moves (i+1) (p (i+1)) A B → ¬ (A : Set M) ⊆ U →
    ∀ y ∈ B, ∃ x ∈ A, d y < d x

variable (f : Base G ↪[lang] M)

def route : ℕ → M := f ∘ Base.path

def atVertex (n : ℕ) [NeZero n] : Vert G n ↪ M :=
  (put G n).trans f.toEmbedding

def carried (L : Levels F e) (n : ℕ) [NeZero n] (x : X) : Finset M :=
  (L.supportAt n x).map (atVertex f n)

omit [DecidableEq M] in
theorem marked_route (h : L.Placed) : MarkedPath (route f) where
  marked i := by
    have eq : f ∘ ![Base.path i] = ![route f i] := by funext j; fin_cases j; rfl
    rw [Marked,← eq,f.map_rel]
    exact (h.marked _ _).mpr rfl
  parent i := by
    have eq : f ∘ ![Base.path (i+1),Base.path i] = ![route f (i+1),route f i] := by
      funext j; fin_cases j <;> rfl
    rw [Parent,← eq,f.map_rel]
    exact (h.parent _ _ _).mpr ⟨rfl,rfl⟩

omit [DecidableEq M] in
theorem sent_value (h : L.Placed) (l : Laws M) (i : ℕ) :
    f (th G i) = l.order.value i := by
  apply (l.order.threshold_iff _ _).mp
  have eq : f ∘ ![th G i] = ![f (th G i)] := by funext j; fin_cases j; rfl
  rw [Threshold,← eq,f.map_rel]
  exact (h.threshold _ _).mpr rfl

end
end VCSimpler.FO.FacePool.Levels
