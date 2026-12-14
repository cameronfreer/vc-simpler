module

public import VCSimpler.FO.AuxiliaryExhaustion
public import VCSimpler.FO.AuxiliaryPathStep
public import VCSimpler.FO.AuxiliaryScheduledPath

/-! # Building a path carrying an exhaustion

At each stage keep the current image of every initial singleton. Only
the one due at this stage is supplied to the child step. After a move
fails the recorded value is immaterial, since the scheduling condition
tests only prefixes on which every move was defined.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset

variable {M : Type} [lang.Structure M] [DecidableEq M] {d : ℕ → ℕ}

namespace Scheduled

private structure Stage (l : Laws M) (s : Unsigned.System ℕ)
    (B : ∀ i, Fin (d i) ↪ ℕ) (i : ℕ) where
  z : M
  node : Node i z
  block : PathStep.Block l (i+1) (Unsigned.enumerate s.data (B i))
  image : ℕ → Finset M

variable {l : Laws M} {s : Unsigned.System ℕ} {B : ∀ i, Fin (d i) ↪ ℕ} {i : ℕ}

/-- Advance all defined images using the same child. -/
private theorem advance (D : Stage l s B i) (bound : d (i+1) ≤ i+1+1)
    (closed : s.data.part (univ.map (B (i+1))))
    (inc : ∃ f : UnsignedCode.Embedding (Unsigned.enumerate s.data (B i))
      (Unsigned.enumerate s.data (B (i+1))), ∀ a, B (i+1) (f a) = B i a) :
    ∃ E : Stage l s B (i+1), Parent i E.z D.z ∧
      (∀ a, ∃ b, B (i+1) b = B i a ∧ Moves (i+1) E.z (D.block.edge a) (E.block.edge b)) ∧
      (∀ y, Moves (i+1) E.z (D.image i) y → ∃ b, D.block.edge b = D.image i) ∧
      ∀ x y, Moves (i+1) E.z (D.image x) y → E.image x = y := by
  classical
  obtain ⟨f,hf⟩ := inc
  obtain ⟨w,F,par,node,mv,check⟩ :=
    D.block.step D.node (D.image i) f (s.admitted _ closed) bound
  let image (x : ℕ) :=
    if h : ∃ y, Moves (i+1) w (D.image x) y then h.choose else ∅
  refine ⟨⟨w,node,F,image⟩,par,fun a => ⟨f a,hf a,mv a⟩,check,?_⟩
  intro x y m
  have h : ∃ y, Moves (i+1) w (D.image x) y := ⟨y,m⟩
  change image x = y
  exact (dite_eq_left h).trans (Moves.unique l h.choose_spec m)

end Scheduled

/-- Build the path for any numbering of the singletons and any compatible
sequence of enumerated blocks. Neither cofinality nor new marks are needed
to perform these steps. -/
theorem buildPath (l : Laws M) (s : Unsigned.System ℕ) (B : ∀ i, Fin (d i) ↪ ℕ)
    (bound : ∀ i, d i ≤ i+1) (closed : ∀ i, s.data.part (univ.map (B i)))
    (inc : ∀ i, ∃ f : UnsignedCode.Embedding (Unsigned.enumerate s.data (B i))
      (Unsigned.enumerate s.data (B (i+1))), ∀ a, B (i+1) (f a) = B i a)
    (e : ℕ → M) :
    ∃ (p : ℕ → M) (F : ∀ i, PathStep.Block l (i+1) (Unsigned.enumerate s.data (B i))),
      (∀ i, Node i (p i)) ∧ (∀ i, Parent i (p (i+1)) (p i)) ∧
      (∀ i a, ∃ b, B (i+1) b = B i a ∧
        Moves (i+1) (p (i+1)) ((F i).edge a) ((F (i+1)).edge b)) ∧
      (∀ i (a : ℕ → Finset M), a 0 = {e i} →
        (∀ j < i, Moves (j+1) (p (j+1)) (a j) (a (j+1))) →
        ∀ y, Moves (i+1) (p (i+1)) (a i) y → ∃ b, (F i).edge b = a i) := by
  obtain ⟨z,hz⟩ := l.marks.nonempty 0
  obtain ⟨F⟩ := PathStep.Block.start l (s.admitted _ (closed 0)) (bound 0)
  let start : Scheduled.Stage l s B 0 := ⟨z,l.marks.typed _ _ hz,F,fun x => {e x}⟩
  let step (i : ℕ) (D : Scheduled.Stage l s B i) :=
    Scheduled.advance D (bound (i+1)) (closed (i+1)) (inc i)
  let t : ∀ i, Scheduled.Stage l s B i :=
    Nat.rec (motive := Scheduled.Stage l s B) start (fun i D => (step i D).choose)
  have move (i : ℕ) (x : ℕ) (y : Finset M)
      (m : Moves (i+1) (t (i+1)).z ((t i).image x) y) : (t (i+1)).image x = y :=
    (step i (t i)).choose_spec.2.2.2 x y m
  refine ⟨fun i => (t i).z,fun i => (t i).block,fun i => (t i).node,
    fun i => (step i (t i)).choose_spec.1,fun i => (step i (t i)).choose_spec.2.1,?_⟩
  intro i a first along
  have agree (j : ℕ) (le : j ≤ i) : (t j).image i = a j := by
    induction j with
    | zero => exact first.symm
    | succ j ih =>
      apply move
      rw [ih (Nat.le_of_succ_le le)]
      exact along j le
  rw [← agree i le_rfl]
  exact (step i (t i)).choose_spec.2.2.1

/-- On the natural-number carrier, scheduling singleton i at step i
covers all level-one edges. The remaining fields are the inputs for
repainting the path and applying `Scheduled.ofPath` with `e := id`. -/
theorem scheduledBuild {I : lang.Structure ℕ} (l : @Laws ℕ I) (s : Unsigned.System ℕ) :
    ∃ (d : ℕ → ℕ) (B : ∀ i, Fin (d i) ↪ ℕ) (p : ℕ → ℕ)
      (F : ∀ i, PathStep.Block l (i+1) (Unsigned.enumerate s.data (B i))),
      (∀ i, Node i (p i)) ∧ (∀ i, Parent i (p (i+1)) (p i)) ∧
      (∀ x, ∃ i a, B i a = x) ∧
      (∀ i a, ∃ b, B (i+1) b = B i a ∧
        Moves (i+1) (p (i+1)) ((F i).edge a) ((F (i+1)).edge b)) ∧
      (∀ x, {x} ∈ edgesOn l.toLocalLaws 1 {x} → ∃ i, id i = x) ∧
      (∀ i (a : ℕ → Finset ℕ), a 0 = {id i} →
        (∀ j < i, Moves (j+1) (p (j+1)) (a j) (a (j+1))) →
        ∀ y, Moves (i+1) (p (i+1)) (a i) y → ∃ b, (F i).edge b = a i) := by
  obtain ⟨d,B,_,bound,closed,exhaust,inc⟩ := exhaustion s
  obtain ⟨p,F,node,parent,step,check⟩ := buildPath l s B bound closed inc id
  exact ⟨d,B,p,F,node,parent,exhaust,step,fun x _ => ⟨x,rfl⟩,check⟩

end VCSimpler.FO.Auxiliary.Survival
