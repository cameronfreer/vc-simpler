module

public import VCSimpler.FO.Count
public import VCSimpler.FO.Compact
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Clopen

/-! # Compact families of systems with the topology of the block predicates -/

@[expose] public section

namespace VCSimpler.FO.Intrinsic.System

open Chart Ordinal Set

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {M N : System ℕ} {ξ η : Ordinal.{0}} {n : ℕ} {f : MapGraph}

def graph (u v : Fin n ↪ ℕ) : MapGraph := Finset.univ.image fun i => (u i,v i)

def Related (ξ : Ordinal.{0}) (M N : System ℕ) (f : MapGraph) :=
  ∃ l r, M.Receiver ξ l ∧ N.Receiver ξ r ∧
    ∃ n, ∃ (a : Block n ξ) (u v : Fin n ↪ ℕ), M.Displays l a u ∧ N.Displays r a v ∧ f = graph u v

def Agrees (M N : System ℕ) (f : MapGraph) :=
  ∀ (n : ℕ) (a : Block n 0) (u v : Fin n ↪ ℕ), graph u v ⊆ f → (M.names a u ↔ N.names a v)

theorem Related.project (h : Related ξ M N f) (le : η ≤ ξ) : Related η M N f := by
  obtain ⟨_,_,p,q,_,_,_,_,o,t,e⟩ := h
  exact ⟨_,_,p.project le,q.project le,_,_,_,_,o.project le,t.project le,e⟩

theorem related_empty (p : M.Reaches ξ) (q : N.Reaches ξ) : Related ξ M N ∅ := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,b⟩ := q
  let d : Block 0 ξ :=
    (Uniform.departing (Fin 0) 1 (Order.lt_succ ξ)).project ξ (Order.le_succ ξ)
  obtain ⟨f,o⟩ := a.empty d
  obtain ⟨g,t⟩ := b.empty d
  exact ⟨_,_,a,b,_,_,_,_,o,t,by simp [graph]⟩

theorem Related.valid (h : Related ξ M N f) : Partial f ∧ Agrees M N f := by
  obtain ⟨_,_,_,_,n,d,u,v,o,t,rfl⟩ := h
  constructor
  · unfold Partial graph
    intro a b c e h k
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
    obtain ⟨j,_,eq'⟩ := Finset.mem_image.mp k
    cases eq; cases eq'
    simp
  intro m a x y sub
  have pre (i : Fin m) : ∃ j, u j = x i ∧ v j = y i := by
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp (sub (Finset.mem_image_of_mem
      (f := fun k => (x k,y k)) (Finset.mem_univ i)))
    exact ⟨j,Prod.mk.inj eq⟩
  choose j hj hk using pre
  let i : Fin m ↪ Fin n := ⟨j,fun r s e =>
    x.injective ((hj r).symm.trans ((congrArg u e).trans (hj s)))⟩
  have left : i.trans u = x := Function.Embedding.ext hj
  have right : i.trans v = y := Function.Embedding.ext hk
  rw [← left,← right]
  have changeSide {L : System ℕ} {w : Fin n ↪ ℕ} (h : L.names (zero d) w)
      (k : L.names a (i.trans w)) : a.Embeds (zero d) i := by
    obtain ⟨z,e,eq⟩ := L.nested k h (by
      unfold carrier; rw [← Finset.map_map]
      exact Finset.map_subset_map.mpr (Finset.subset_univ _))
    exact (show z = i from Function.Embedding.ext fun k =>
      w.injective (DFunLike.congr_fun eq k)) ▸ e
  exact ⟨fun h => N.restrict t.1 (changeSide o.1 h),fun h => M.restrict o.1 (changeSide t.1 h)⟩

theorem Related.step (h : Related (Order.succ ξ) M N f) (a : ℕ) :
    ∃ g, Related ξ M N g ∧ f ⊆ g ∧ ∃ b, (a,b) ∈ g := by
  obtain ⟨_,_,p,q,_,_,u,v,o,t,rfl⟩ := h
  obtain ⟨_,_,x,k,sub⟩ := p.cover (insert a (carrier u))
  obtain ⟨ha,hx⟩ := Finset.insert_subset_iff.mp sub
  obtain ⟨i,e,rfl⟩ := o.nested k hx
  obtain ⟨y,b,rfl⟩ := q.oneMove t e k
  have le := Order.le_succ ξ
  refine ⟨_,⟨_,_,p.project le,q.project le,_,_,_,_,k.project le,b,rfl⟩,?_,?_⟩
  · intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨i j,Finset.mem_univ _,rfl⟩
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ha
  exact ⟨y j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩

def flip (f : MapGraph) : MapGraph := f.image Prod.swap

@[simp] theorem mem_flip {p : ℕ × ℕ} : p ∈ flip f ↔ p.swap ∈ f := by
  simp [flip,Prod.swap_eq_iff_eq_swap]

theorem Related.swap (h : Related ξ M N f) : Related ξ N M (flip f) := by
  obtain ⟨_,_,p,q,_,_,u,v,o,t,rfl⟩ := h
  exact ⟨_,_,q,p,_,_,_,_,t,o,by simp [flip,graph,Finset.image_image,Function.comp_def]⟩

theorem reaches_of_uncountable {X : Type*} [Uncountable X] (s : X → System ℕ)
    (inj : ∀ x y, Nonempty (Iso (s x) (s y)) → x = y) (lt : ξ < ω₁) :
    ∃ x, (s x).Reaches ξ := by
  let q (x : X) : Types := ⟦s x⟧
  have one : Function.Injective q := fun x y h => inj x y (Quotient.exact h)
  by_contra! missing
  have h (x : X) : height (q x) < ξ := by
    by_contra! ge
    obtain ⟨e⟩ : Nonempty (Iso (q x).out (s x)) := Quotient.exact (Quotient.out_eq (q x))
    exact missing x (e.symm.reaches ((height_spec _).2.1.below ge))
  have small := TauCeti.countable_preimage_Iio_of_lt_omega_one (r := height) lt
    (fun _ le => countable_height (le.trans lt))
  let e : X ↪ (height ⁻¹' Iio ξ) := ⟨fun x => ⟨q x,h x⟩, fun _ _ s => one (congrArg Subtype.val s)⟩
  have := small.to_subtype
  exact not_countable e.injective.countable

/-- Two compact uncountable families, each separated by isomorphism
internally, must meet up to isomorphism. Only the block predicates need
to vary continuously in the parameters. -/
theorem compact_overlap {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [Uncountable X]
    [TopologicalSpace Y] [CompactSpace Y] [Uncountable Y]
    (s : X → System ℕ) (t : Y → System ℕ)
    (cs : ∀ n (d : Block n 0) f, IsClopen {x | (s x).names d f})
    (ct : ∀ n (d : Block n 0) f, IsClopen {y | (t y).names d f})
    (one : ∀ x y, Nonempty (Iso (s x) (s y)) → x = y)
    (two : ∀ x y, Nonempty (Iso (t x) (t y)) → x = y) :
    ∃ x y, Nonempty (Iso (s x) (t y)) := by
  let agree (f : MapGraph) := {p : X × Y | Agrees (s p.1) (t p.2) f}
  have cl (f) : IsClosed (agree f) := by
    simp only [agree,Agrees,ofPred_forall]
    refine isClosed_iInter fun n => isClosed_iInter fun d => isClosed_iInter fun u =>
      isClosed_iInter fun v => isClosed_iInter fun _ => ?_
    have a := (cs n d u).preimage (continuous_fst (X := X) (Y := Y))
    have b := (ct n d v).preimage (continuous_snd (X := X) (Y := Y))
    convert (a.isClosed.inter b.isClosed).union
      (a.isOpen.isClosed_compl.inter b.isOpen.isClosed_compl) using 1
    ext p
    simp; tauto
  let J (ξ) : Set MapGraph := {f | ∃ x y, Related ξ (s x) (t y) f}
  have start (α) (lt : α < ω₁) : ∅ ∈ J α := by
    obtain ⟨x,p⟩ := reaches_of_uncountable s one lt
    obtain ⟨y,q⟩ := reaches_of_uncountable t two lt
    exact ⟨x,y,related_empty p q⟩
  obtain ⟨p,e,h⟩ := compact_match agree cl
    (fun _ _ sub p ag n d x y small => ag n d x y (small.trans sub)) J
    (by rintro _ _ le _ f ⟨x,y,w⟩; exact ⟨x,y,w.project le⟩) start
    (by rintro _ _ f ⟨x,y,w⟩; exact ⟨w.valid.1,⟨(x,y),w.valid.2⟩⟩)
    (by
      rintro _ _ f ⟨x,y,w⟩ a
      obtain ⟨g,r,i,b⟩ := w.step a
      exact ⟨g,⟨x,y,r⟩,i,b⟩)
    (by
      rintro _ _ f ⟨x,y,w⟩ b
      obtain ⟨g,r,i,a,k⟩ := w.swap.step b
      refine ⟨_,⟨x,y,r.swap⟩,?_,a,mem_flip.mpr k⟩
      intro z hz
      exact mem_flip.mpr (i (mem_flip.mpr (by simpa using hz))))
  refine ⟨p.1,p.2,⟨⟨e,?_⟩⟩⟩
  intro n d u
  let v := u.trans e.toEmbedding
  have ok : ∀ z ∈ graph u v, e z.1 = z.2 := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    rfl
  exact h _ ok _ d u v (Finset.Subset.refl _)

theorem compact_countable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : X → System ℕ) (cs : ∀ n (d : Block n 0) f, IsClopen {x | (s x).names d f})
    (one : ∀ x y, Nonempty (Iso (s x) (s y)) → x = y) : Countable X := by
  classical
  let I := Σ n : ℕ, Block n 0 × (Fin n ↪ ℕ)
  have ct (n) := Chart.countable_at 0 (omega_pos 1) n
  have emb (n : ℕ) : Countable (Fin n ↪ ℕ) :=
    (show Function.Injective (fun e : Fin n ↪ ℕ => (e : Fin n → ℕ)) from
      fun _ _ eq => Function.Embedding.ext (congrFun eq)).countable
  let A (i : I) := {x | (s x).names i.2.1 i.2.2}
  have split (i : I) : (A i).Countable ∨ (A i)ᶜ.Countable := by
    by_contra! big
    have : Uncountable (A i) := by
      rw [uncountable_iff_not_countable]
      exact mt countable_coe_iff.mp big.1
    have : Uncountable ((A i)ᶜ : Set X) := by
      rw [uncountable_iff_not_countable]
      exact mt countable_coe_iff.mp big.2
    have cl : IsClopen (A i) := cs _ _ _
    have := isCompact_iff_compactSpace.mp cl.isClosed.isCompact
    have := isCompact_iff_compactSpace.mp cl.isOpen.isClosed_compl.isCompact
    obtain ⟨x,y,e⟩ := compact_overlap (fun x : A i => s x)
      (fun y : ((A i)ᶜ : Set X) => s y)
      (fun n d f => (cs n d f).preimage continuous_subtypeVal)
      (fun n d f => (cs n d f).preimage continuous_subtypeVal)
      (fun _ _ h => Subtype.ext (one _ _ h)) (fun _ _ h => Subtype.ext (one _ _ h))
    exact y.property ((one _ _ e) ▸ x.property)
  have rare (i : I) : ∃ B : Set X, B.Countable ∧
      ∀ x ∉ B, ∀ y ∉ B, (x ∈ A i ↔ y ∈ A i) := by
    rcases split i with h|h
    · exact ⟨_,h,fun _ hx _ hy => iff_of_false hx hy⟩
    · exact ⟨_,h,fun _ hx _ hy => iff_of_true (not_not.mp hx) (not_not.mp hy)⟩
  choose B small same using rare
  have rest : (⋃ i, B i)ᶜ.Subsingleton := by
    intro x hx y hy
    refine one _ _ ⟨⟨Equiv.refl _,?_⟩⟩
    intro n d f
    exact same ⟨n,d,f⟩ x (fun m => hx (mem_iUnion.mpr ⟨_,m⟩)) y
      (fun m => hy (mem_iUnion.mpr ⟨_,m⟩))
  have all := (countable_iUnion small).union rest.countable
  rw [union_compl_self] at all
  exact countable_univ_iff.mp all

end VCSimpler.FO.Intrinsic.System
