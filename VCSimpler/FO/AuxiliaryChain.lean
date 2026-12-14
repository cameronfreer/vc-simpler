module

public import VCSimpler.FO.AuxiliaryConstruction
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.DirectLimit

/-! # Meeting finite lists of extension requirements

At each step meet every requirement on every tuple in the current
structure. The next structure is still finite. Each tuple of the direct
limit comes from some stage, so its witnesses occur at the next stage.
Compactness lets the height of the diagrams depend on the finite list.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction

open FirstOrder FirstOrder.Language

/-- Finite structures available for one construction. The index may carry
extra data, such as an unmarked reduct and a chosen path. -/
structure Family where
  Index : Type 1
  obj : Index → Type
  [finite : ∀ i, Finite (obj i)]
  [inh : ∀ i, Nonempty (obj i)]
  [str : ∀ i, lang.Structure (obj i)]

attribute [instance] Family.finite Family.inh Family.str

/-- An axiom presented as requests over finite tuples. A solved request
stays solved along every induced embedding. -/
structure Request (σ : lang.Sentence) where
  Params : Type
  [finite : Finite Params]
  solved : ∀ {A : Type} [lang.Structure A], (Params → A) → Prop
  mono : ∀ {A B : Type} [lang.Structure A] [lang.Structure B] (f : A ↪[lang] B)
    (v : Params → A), solved v → solved (f ∘ v)
  iff_all : ∀ (A : Type) [lang.Structure A], A ⊨ σ ↔ ∀ v : Params → A, solved v

attribute [instance] Request.finite

namespace Family

variable (K : Family) {σ : lang.Sentence}

def Possible (q : Request σ) : Prop :=
  ∀ i (v : q.Params → K.obj i), ∃ (j : K.Index) (e : K.obj i ↪[lang] K.obj j), q.solved (e ∘ v)

def Dense (σ : lang.Sentence) : Prop := ∃ q : Request σ, K.Possible q

/-- The local universal-existential axioms already have witnesses inside
each diagram of sufficient height. -/
theorem dense_of_models (syn : ∃ n, ∃ ψ : lang.BoundedFormula Empty n,
    ψ.IsExistential ∧ σ = ψ.alls) (sat : ∀ i, K.obj i ⊨ σ) : K.Dense σ := by
  obtain ⟨n, ψ, he, rfl⟩ := syn
  let q : Request ψ.alls := {
    Params := Fin n
    solved := fun v => ψ.Realize default v
    mono := by
      intro A B _ _ f v h
      have t := he.realize_embedding f h
      rwa [Subsingleton.elim (f ∘ (default : Empty → A)) (default : Empty → B)] at t
    iff_all := fun A _ => by rw [Sentence.Realize, BoundedFormula.realize_alls] }
  refine ⟨q, fun i v => ⟨i, FirstOrder.Language.Embedding.refl lang _, ?_⟩⟩
  exact (q.iff_all _).mp (sat i) v

variable {K} {T : Finset lang.Sentence} (q : ∀ σ : T, Request σ.val)
  (avail : ∀ σ : T, K.Possible (q σ))

include avail in
/-- Batch witnesses for all parameter tuples in the starting structure.
New tuples will be addressed in the next batch. -/
theorem batch (i : K.Index) :
    ∃ (j : K.Index) (e : K.obj i ↪[lang] K.obj j),
      ∀ (σ : T) (v : (q σ).Params → K.obj i), (q σ).solved (e ∘ v) := by
  classical
  let Jobs := Σ σ : T, (q σ).Params → K.obj i
  have aux (s : Finset Jobs) : ∃ (j : K.Index) (e : K.obj i ↪[lang] K.obj j),
      ∀ p ∈ s, (q p.1).solved (e ∘ p.2) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨i, FirstOrder.Language.Embedding.refl lang _, by simp⟩
    | @insert p s _ ih =>
      obtain ⟨j, e, he⟩ := ih
      obtain ⟨k, f, hf⟩ := avail p.1 j (e ∘ p.2)
      refine ⟨k, f.comp e, ?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hf
      · exact (q r.1).mono f _ (he r hr)
  let := Fintype.ofFinite Jobs
  obtain ⟨j,e,ok⟩ := aux Finset.univ
  exact ⟨j,e,fun σ v => ok ⟨σ,v⟩ (Finset.mem_univ _)⟩

theorem satisfiable (K : Family) (i₀ : K.Index) {T : Finset lang.Sentence}
    (h : ∀ σ ∈ T, K.Dense σ) : Theory.IsSatisfiable (L := lang) (T : lang.Theory) := by
  classical
  choose q avail using fun σ : T => h σ.val σ.property
  choose next step ok using batch q avail
  let I : ℕ → K.Index := Nat.rec (motive := fun _ => K.Index) i₀ (fun _ i => next i)
  let A : ℕ → Type := fun n => K.obj (I n)
  let str : ∀ n, lang.Structure (A n) := fun n => K.str (I n)
  let e : ∀ n : ℕ, @FirstOrder.Language.Embedding lang (A n) (A (n+1))
      (str n) (str (n+1)) := fun n => step (I n)
  let f := @DirectedSystem.natLERec lang A str e
  let M := @Language.DirectLimit lang ℕ _ A str f _ _
  let incl := @DirectLimit.of lang ℕ _ A str f _ _ _
  have : Nonempty M := Nonempty.map (incl 0) (K.inh (I 0))
  have comm (i : ℕ) (x : A i) : incl (i+1) (e i x) = incl i x := by
    have he : f i (i+1) (Nat.le_succ i) x = e i x := by
      rw [show f i (i+1) (Nat.le_succ i) = DirectedSystem.natLERec e i (i+1) (Nat.le_succ i)
        from rfl, DirectedSystem.natLERec, Nat.leRecOn_succ le_rfl, Nat.leRecOn_self]
      rfl
    rw [← he]
    exact DirectLimit.of_f
  have model : M ⊨ (T : lang.Theory) := by
    rw [Theory.model_iff]
    intro σ hσ
    let s : T := ⟨σ, hσ⟩
    apply ((q s).iff_all M).mpr
    intro v
    obtain ⟨i,w,hw⟩ := DirectLimit.exists_quotient_mk'_sigma_mk'_eq A f v
    have eq : v = incl (i+1) ∘ (e i ∘ w) := by
      funext a
      rw [Function.comp_apply, Function.comp_apply, comm, hw]
      exact (DirectLimit.of_apply).symm
    rw [eq]
    exact (q s).mono (incl (i+1)) _ (ok (I i) s w)
  exact ⟨Theory.ModelType.of _ M⟩

/-- Different finite fragments may require different types of diagram.
No compatibility between different heights is needed. -/
theorem compact (F : ℕ → Family) (start : ∀ h, 0 < h → (F h).Index) (S : lang.Theory)
    (eventual : ∀ σ ∈ S, ∃ n, ∀ h ≥ n, (F h).Dense σ) : S.IsSatisfiable := by
  apply Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
  intro T sub
  choose n hn using fun σ : T => eventual σ.val (sub σ.property)
  let h := (Finset.univ.sup n) + 1
  apply (F h).satisfiable (start h (Nat.succ_pos _))
  intro σ hσ
  exact hn ⟨σ,hσ⟩ h (le_trans (Finset.le_sup (f := n) (Finset.mem_univ _)) (Nat.le_succ _))

end Family

end VCSimpler.FO.Auxiliary.Construction
