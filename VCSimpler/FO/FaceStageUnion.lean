module

public import VCSimpler.FO.FaceStageData
import VCSimpler.FO.FaceStageChain
import VCSimpler.FO.FaceStageLaws
import VCSimpler.FO.FaceStageBirth

/-! # Upper bounds for nonempty chains of witness stages

The union identifies seed points by their fixed addresses. The preimage
of the union seed in each stage is therefore exactly the stage seed.
This lets the same finite cover transport both birth requests and descent.
-/

@[expose] public section
namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder FirstOrder.Language FacePool.Levels
open scoped Classical

/-- A nonempty chain has an upper bound preserving the addresses, birth
ordinals and exact request sets of every stage. -/
theorem Tower.upper {A : Type} [lang.Structure A] {p : ℕ → A} {slot : Job (A ⊕ A) ↪ A}
    (c : Set (Tower p slot)) (hc : IsChain (· ≤ ·) c) (ne : c.Nonempty) : BddAbove c := by
  let i₀ : ↥c := ⟨ne.choose,ne.choose_spec⟩
  let _ : Nonempty ↥c := ⟨i₀⟩
  obtain ⟨M,str,addr,d,req,f,addr_eq,d_eq,req_eq,cover⟩ :=
    chain_union (ι := ↥c) (A := fun i => i.val.M) (fun i => i.val.addr)
      (fun i => i.val.d) (fun i => i.val.req) (fun i j => hc.total i.property j.property)
  let _ := str
  let seed : A ↪[lang] M := (f i₀).comp i₀.val.seed
  have fixed (a : A) : addr (seed a) = Sum.inl a :=
    (addr_eq i₀ _).trans (i₀.val.fixed a)
  have same (i : ↥c) (a : A) : seed a = f i (i.val.seed a) :=
    addr.injective ((fixed a).trans ((addr_eq i _).trans (i.val.fixed a)).symm)
  have original (i : ↥c) : Set.range i.val.seed = f i ⁻¹' Set.range seed := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a,same i a⟩
    · rintro ⟨a,hit⟩
      exact ⟨a,(f i).injective ((same i a).symm.trans hit)⟩
  have points (x : M) : ∃ i, x ∈ Set.range (f i) := by
    obtain ⟨i,sub⟩ := cover {x} (Set.finite_singleton x)
    exact ⟨i,sub (Set.mem_singleton x)⟩
  have orders (x : M) (hx : InOrder x) : x ∈ Set.range seed := by
    obtain ⟨i,y,rfl⟩ := points x
    change y ∈ f i ⁻¹' Set.range seed
    rw [← original i]
    apply i.val.orders y
    apply ((f i).map_rel SortTag.order.symbol ![y]).mp
    rw [show f i ∘ ![y] = ![f i y] by funext j; fin_cases j; rfl]
    exact hx
  obtain ⟨ord,laws⟩ := stage_laws f (fun i => i.val.ord) (fun i => i.val.laws) cover
  have births (n : ℕ) [NeZero n] :
      ∃ b : Births n (seed (p n)) (Set.range seed), b.request = req (n-1) := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k =>
      exact Births.of_cover ↥c (n := k+1) f (path := fun i => i.val.seed (p (k+1)))
        (fun i => same i _) original (fun i => i.val.birth (k+1)) cover (req k)
        (fun i => req_eq i k)
  have down : Descends (seed ∘ p) (Set.range seed) d :=
    Descends.of_cover f (paths := fun i => i.val.seed ∘ p)
      (seeds := fun i => Set.range i.val.seed) (birth := fun i => i.val.d)
      (fun i => funext fun n => same i (p n)) d_eq (fun i => (original i).le)
      (fun i => i.val.down) (fun S => cover S S.finite_toSet)
  let U : Tower p slot := {
    M := M
    addr := addr
    seed := seed
    fixed := fixed
    ord := ord
    orders := orders
    laws := laws
    birth := fun n _ => (births n).choose
    d := d
    down := down
    used := Reserved.of_cover f (fun i => i.val.addr) addr_eq (fun i => i.val.used) points }
  refine ⟨U,?_⟩
  intro T hT
  let i : ↥c := ⟨T,hT⟩
  refine ⟨f i,addr_eq i,d_eq i,?_⟩
  intro n x
  exact (congrFun (births (n+1)).choose_spec (f i x)).trans (req_eq i n x)

end VCSimpler.FO.Auxiliary.FaceWeight
