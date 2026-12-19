module

public import VCSimpler.FO.Levels
public import VCSimpler.Uniform
public import TauCeti.SetTheory.Cardinal.AlephOne

/-! # Unique lifts and last stages of the admitted systems -/

@[expose] public section

namespace VCSimpler.FO.Intrinsic.System

open Chart

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {M : System X} {N : System Y}
  {ξ η : Ordinal.{0}} {l : X → Stamp} {n m : ℕ}

open Ordinal

theorem Displays.nested {a : Block n ξ} {d : Block m ξ} {f g}
    (u : M.Displays l a f) (v : M.Displays l d g) (sub : carrier f ⊆ carrier g) :
    ∃ i, a.Embeds d i ∧ i.trans g = f := by
  obtain ⟨i,h,rfl⟩ := M.nested u.1 v.1 sub
  exact ⟨i,⟨h.closed,h.order,h.row,fun x => (u.2 x).symm.trans (v.2 (i x))⟩,rfl⟩

theorem Legal.cover (h : M.Legal ξ l) (S : Finset X) :
    ∃ n, ∃ (d : Block n ξ) (f : Fin n ↪ X), M.Displays l d f ∧ S ⊆ carrier f := by
  obtain ⟨_,_,f,o,s⟩ := M.cover S
  exact ⟨_,_,f,h.shows o,s⟩

theorem Legal.empty (h : M.Legal ξ l) (a : Block 0 ξ) :
    ∃ f, M.Displays l a f := by
  obtain ⟨n,d,g,showing,_⟩ := h.cover ∅
  let i : Fin 0 ↪ Fin n := ⟨Fin.elim0,Function.injective_of_subsingleton _⟩
  refine ⟨_,showing.restrict (i := i) ⟨?_,?_,fun _ x => Fin.elim0 x,fun x => Fin.elim0 x⟩⟩
  · intro S
    rw [show S = ∅ from Subsingleton.elim .., Finset.map_empty]
    exact iff_of_true a.tables.empty_closed d.tables.empty_closed
  · intro S T
    rw [show S = T from Subsingleton.elim ..]
    exact iff_of_true (a.tables.order.le_refl _) (d.tables.order.le_refl _)

theorem Receiver.singleton (h : M.Receiver ξ l) {β} (lt : β < ξ) (d : ℕ+) :
    ∃ f, M.Displays l (Uniform.departing (Fin 1) d lt) f := by
  let c := Uniform.departing (Fin 1) d lt
  let i : Fin 0 ↪ Fin 1 := Fin.castAddEmb 1
  have part : c.tables.closed (carrier i) := trivial
  obtain ⟨f,hf⟩ := h.empty (c.restrict i part)
  have top : finalTop c.label = ∅ := by ext; simp [c,Uniform.departing,finalTop]
  obtain ⟨g,hg,_⟩ := h.receive hf (admitted_singleton _) (c.restrict_embeds i part) (by
    unfold Fixed
    rw [top]
    exact fun _ s _ => Finset.subset_empty.mp s)
  exact ⟨g,hg⟩

theorem Receiver.departure (h : M.Receiver ξ l) {β} (lt : β < ξ) :
    ∃ x, l x = some (β,1) := by
  obtain ⟨f,hf⟩ := h.singleton lt 1
  exact ⟨f 0,hf.2 0⟩

theorem Receiver.high (h : M.Receiver (Order.succ ξ) l) (S : Finset X) (k : ℕ) :
    ∃ n, ∃ (d : Block n (Order.succ ξ)) (f : Fin n ↪ X),
      M.Displays l d f ∧ S ⊆ carrier f ∧ k < d.atGrade ξ := by
  let w : ℕ+ := ⟨k+1,Nat.succ_pos _⟩
  obtain ⟨u,o⟩ := h.singleton (Order.lt_succ ξ) w
  obtain ⟨n,d,f,hd,s⟩ := h.cover (S ∪ carrier u)
  obtain ⟨i,e,_⟩ := o.nested hd (Finset.subset_union_right.trans s)
  refine ⟨n,d,f,hd,Finset.subset_union_left.trans s,lt_of_lt_of_le ?_ (e.atGrade_le ξ)⟩
  unfold atGrade
  rw [show (Uniform.departing (Fin 1) w (Order.lt_succ ξ)).tables =
    Uniform.tables (Fin 1) w from rfl, Uniform.grade w ⟨0,mem_startingMask.mpr le_rfl⟩]
  exact Nat.lt_succ_self _

/-- For each point and each test level a single finite cover decides both
offsets. There is no need to choose an exhaustion of the two lifts. -/
theorem Receiver.uniqueNext {r : X → Stamp} (u : M.Receiver (Order.succ ξ) l)
    (v : M.Receiver (Order.succ ξ) r) (eq : ∀ x, (l x).project ξ = (r x).project ξ) : l = r := by
  obtain ⟨x,hx⟩ := u.departure (Order.lt_succ ξ)
  obtain ⟨y,hy⟩ := v.departure (Order.lt_succ ξ)
  funext z
  apply Stamp.successor_ext (u.visible z) (v.visible z) (eq z)
  intro hz
  apply ENat.eq_of_forall_natCast_le_iff
  intro k
  obtain ⟨n,d,f,o,s,high⟩ := u.high {x,y,z} (k+1)
  obtain ⟨a,_,ha⟩ := Finset.mem_map.mp (s (show x ∈ ({x,y,z} : Finset X) by simp))
  obtain ⟨b,_,hb⟩ := Finset.mem_map.mp (s (show y ∈ ({x,y,z} : Finset X) by simp))
  obtain ⟨c,_,hc⟩ := Finset.mem_map.mp (s (show z ∈ ({x,y,z} : Finset X) by simp))
  have right := v.law o.1 ξ (Order.lt_succ ξ)
  have same : startingMask (r ∘ f) ξ = startingMask d.label ξ := by
    ext i
    simp only [mem_startingMask,Function.comp_apply,← Stamp.project_eq_none,← o.2,eq]
  rw [same] at right
  have atx : d.label a = some (ξ,1) := (o.2 a).symm.trans (ha ▸ hx)
  have aty : r (f b) = some (ξ,1) := by rw [hb,hy]
  have bx : a ∈ startingMask d.label ξ := mem_startingMask.mpr (by rw [atx]; exact le_rfl)
  have by' : b ∈ startingMask d.label ξ := same ▸ mem_startingMask.mpr (by
    change (r (f b)).Present ξ; rw [aty]; exact le_rfl)
  have bz : c ∈ startingMask d.label ξ := mem_startingMask.mpr (by rw [← o.2,hc]; exact hz)
  have lo : (1 : ℕ∞) < d.atGrade ξ := by exact_mod_cast (show 1 < d.atGrade ξ by omega)
  have leftCap := d.tables.low_forces_row (d.blocks ξ (Order.lt_succ ξ)) bx
    (by rw [atx]; simpa [Stamp.offset] using lo) c bz
  have rightCap := d.tables.low_forces_row right by'
    (by rw [aty]; simpa [Stamp.offset] using lo) c bz
  have hcap := leftCap.trans rightCap.symm
  rw [← o.2,hc] at hcap
  have hk : (k : ℕ∞) ≤ d.atGrade ξ := ENat.natCast_le_natCast.mpr (by omega)
  exact ⟨fun h => le_trans (le_min h hk) (le_trans hcap.le (min_le_left ..)),
    fun h => le_trans (le_min h hk) (le_trans hcap.ge (min_le_left ..))⟩

theorem Receiver.unique {r : X → Stamp} (u : M.Receiver ξ l) (v : M.Receiver ξ r) : l = r := by
  induction ξ using Ordinal.limitRecOn generalizing l r with
  | zero =>
    have at_zero (s : Stamp) : s.project 0 = none := by cases s <;> simp [Stamp.project]
    exact funext fun x => (u.visible x).symm.trans ((at_zero _).trans
      ((at_zero _).symm.trans (v.visible x)))
  | add_one α ih =>
    exact u.uniqueNext v (congrFun (ih (u.project (Order.le_succ α)) (v.project (Order.le_succ α))))
  | limit α hl ih =>
    funext x
    obtain ⟨j,hj⟩ := Stamp.finite_visible hl (fun t : Bool => if t then l x else r x)
      (fun t => by cases t <;> simp [u.visible,v.visible])
    simpa only [show (l x).project j = l x by simpa using hj true,
      show (r x).project j = r x by simpa using hj false] using congrFun
        (ih j j.property (u.project j.property.le) (v.project j.property.le)) x

def Reaches (M : System X) (ξ : Ordinal.{0}) := ∃ l, M.Receiver ξ l

theorem Reaches.below (h : M.Reaches ξ) (le : η ≤ ξ) : M.Reaches η := by
  obtain ⟨_,r⟩ := h
  exact ⟨_,r.project le⟩

theorem Reaches.limit (hd : Order.IsSuccLimit ξ) (h : ∀ η < ξ, M.Reaches η) :
    M.Reaches ξ := by
  let tower (i : Set.Iio ξ) := (h i i.property).choose
  have recv (i : Set.Iio ξ) : M.Receiver i (tower i) := (h i i.property).choose_spec
  obtain ⟨s,r,_⟩ := receiver_limit hd tower recv (fun i j le =>
    congrFun (((recv j).project le).unique (recv i)))
  exact ⟨s,r⟩

theorem Receiver.steps (r : M.Receiver ξ l) : Nonempty (Set.Iio ξ ↪ X) := by
  have hit (i : Set.Iio ξ) : ∃ x, l x = some (i.val,1) := r.departure i.property
  choose f hf using hit
  exact ⟨⟨f,fun i j e => Subtype.ext (congrArg Prod.fst
    (Option.some.inj ((hf i).symm.trans ((congrArg l e).trans (hf j)))))⟩⟩

theorem last_stage (M : System X) [Countable X] [Infinite X] :
    ∃ ρ < ω₁, M.Reaches ρ ∧ ¬ M.Reaches (Order.succ ρ) := by
  by_contra! step
  have all : ∀ ξ ≤ ω₁, M.Reaches ξ := by
    intro ξ
    induction ξ using Ordinal.limitRecOn with
    | zero => exact fun _ => ⟨_,M.receiver_zero⟩
    | add_one α ih => exact fun le => step _ (Order.succ_le_iff.mp le) (ih (Order.succ_le_iff.mp le).le)
    | limit α hl ih => exact fun le => Reaches.limit hl fun β lt => ih β lt (lt.le.trans le)
  obtain ⟨_,r⟩ := all _ le_rfl
  obtain ⟨e⟩ := r.steps
  exact TauCeti.not_countable_Ico_omega_one (omega_pos 1)
    ((Set.countable_coe_iff.mp e.injective.countable).mono Set.Ico_subset_Iio_self)

end VCSimpler.FO.Intrinsic.System
