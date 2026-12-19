module

public import VCSimpler.FO.Terminal
import Mathlib.Order.Ideal

/-! # Back-and-forth for countable systems of admitted blocks -/

@[expose] public section

namespace VCSimpler.FO.Intrinsic.System

open Chart

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {M : System X} {N : System Y}
  {ξ : Ordinal.{0}} {l : X → Stamp} {v : Y → Stamp} {n m r : ℕ}

structure Iso (M : System X) (N : System Y) extends X ≃ Y where
  names {n : ℕ} (a : Block n 0) (f : Fin n ↪ X) :
    M.names a f ↔ N.names a (f.trans toEquiv.toEmbedding)

structure BoundedReceiver (M : System X) (ξ : Ordinal.{0}) (l : X → Stamp) (K : ℕ∞)
    : Prop extends M.Legal ξ l where
  bound {m : ℕ} {d : Block m ξ} {g} : M.Displays l d g → (d.topGrade : ℕ∞) ≤ K
  receive {n m : ℕ} {a : Block n ξ} {d : Block m ξ} {f} {i : Fin n ↪ Fin m} :
    M.Displays l a f → Admitted m (zero d) → a.Embeds d i → (d.topGrade : ℕ∞) ≤ K →
    ∃ g, M.Displays l d g ∧ i.trans g = f

namespace Twin

variable {f : Fin r ↪ X} {g : Fin r ↪ Y}

/-- Both copies retain the original correspondence on the root. -/
structure Pair (M : System X) (N : System Y) (ξ : Ordinal.{0}) (l : X → Stamp)
    (v : Y → Stamp) (f : Fin r ↪ X) (g : Fin r ↪ Y) where
  size : ℕ
  d : Block size ξ
  x : Fin size ↪ X
  y : Fin size ↪ Y
  left : M.Displays l d x
  right : N.Displays v d y
  root : Fin r ↪ Fin size
  src : root.trans x = f
  dst : root.trans y = g

local notation "P" => Pair M N ξ l v f g

instance : Preorder (Pair M N ξ l v f g) where
  le a b := ∃ i : Fin a.size ↪ Fin b.size, i.trans b.x = a.x ∧ i.trans b.y = a.y
  le_refl _ := ⟨Function.Embedding.refl _,rfl,rfl⟩
  le_trans := by
    rintro a b c ⟨i,h,k⟩ ⟨j,u,w⟩
    exact ⟨i.trans j,(congrArg (i.trans ·) u).trans h,(congrArg (i.trans ·) w).trans k⟩

def Pair.flip (p : P) : Pair N M ξ v l g f :=
  ⟨_,p.d,p.y,p.x,p.right,p.left,p.root,p.dst,p.src⟩

def Move (M : System X) (N : System Y) (ξ : Ordinal.{0}) (l : X → Stamp)
    (v : Y → Stamp) (f : Fin r ↪ X) (g : Fin r ↪ Y) :=
  ∀ (p : Pair M N ξ l v f g) {m} {d : Block m ξ} {x} {i : Fin p.size ↪ Fin m},
    M.Displays l d x → p.d.Embeds d i → i.trans x = p.x →
    ∃ y, N.Displays v d y ∧ i.trans y = p.y

theorem forth (law : M.Legal ξ l) (move : Move M N ξ l v f g) (p : P) (s : Finset X) :
    ∃ q : P, p ≤ q ∧ s ⊆ carrier q.x := by
  obtain ⟨_,_,x,o,h⟩ := M.cover (carrier p.x ∪ s)
  obtain ⟨i,t,e⟩ := M.nested p.left.1 o (Finset.subset_union_left.trans h)
  have fits : p.d.Embeds (law.chart o) i :=
    ⟨t.closed,t.order,t.row,fun j => (p.left.2 j).symm.trans
      (congrArg l (DFunLike.congr_fun e j).symm)⟩
  obtain ⟨y,u,w⟩ := move p (law.shows o) fits e
  exact ⟨⟨_,_,x,y,law.shows o,u,p.root.trans i,(congrArg (p.root.trans ·) e).trans p.src,
    (congrArg (p.root.trans ·) w).trans p.dst⟩,⟨i,e,w⟩,Finset.subset_union_right.trans h⟩

theorem preserves (e : X ≃ Y)
    (cover : ∀ s : Finset X, ∃ p : P, s ⊆ carrier p.x ∧ ∀ j, e (p.x j) = p.y j)
    {a : Block n 0} {u} (o : M.names a u) : N.names a (u.trans e.toEmbedding) := by
  obtain ⟨p,h,k⟩ := cover (carrier u)
  obtain ⟨i,t,rfl⟩ := M.nested o p.left.1 h
  rw [show (i.trans p.x).trans e.toEmbedding = i.trans p.y from
    Function.Embedding.ext fun j => k (i j)]
  exact N.restrict p.right.1 t

theorem iso [Countable X] [Countable Y] (a : M.Legal ξ l) (b : N.Legal ξ v)
    (u : Move M N ξ l v f g) (w : Move N M ξ v l g f) (start : P) :
    ∃ e : Iso M N, f.trans e.toEquiv.toEmbedding = g := by
  let _ := Encodable.ofCountable (Finset X × Finset Y)
  let D : Finset X × Finset Y → Order.Cofinal P := fun s =>
    ⟨{p | s.1 ⊆ carrier p.x ∧ s.2 ⊆ carrier p.y},by
      intro p
      obtain ⟨q,h,k⟩ := forth a u p s.1
      obtain ⟨z,⟨i,t,e⟩,j⟩ := forth b w q.flip s.2
      refine ⟨z.flip,⟨k.trans ?_,j⟩,le_trans h ⟨i,e,t⟩⟩
      change i.trans z.y = q.flip.y at e
      change carrier q.flip.y ⊆ carrier z.y
      rw [← e]
      unfold carrier
      rw [← Finset.map_map]
      exact Finset.map_subset_map.mpr (Finset.subset_univ _)⟩
  let c := Order.sequenceOfCofinals start D
  have mono : Monotone c := Order.sequenceOfCofinals.monotone _ _
  have hit (s : Finset X) (t : Finset Y) :
      ∃ k, s ⊆ carrier (c k).x ∧ t ⊆ carrier (c k).y :=
    ⟨_,Order.sequenceOfCofinals.encode_mem start D (s,t)⟩
  have total (x : X) : ∃ k, ∃ i, (c k).x i = x := by
    obtain ⟨k,h,_⟩ := hit {x} ∅
    obtain ⟨i,_,e⟩ := Finset.mem_map.mp (h (Finset.mem_singleton_self x))
    exact ⟨k,i,e⟩
  choose k i hi using total
  let F (x : X) := (c (k x)).y (i x)
  have agree (j) (t) : F ((c j).x t) = (c j).y t := by
    let x := (c j).x t
    obtain ⟨d,h,s⟩ := mono (le_max_left (k x) j)
    obtain ⟨e,l',v'⟩ := mono (le_max_right (k x) j)
    have eq : d (i x) = e t := (c _).x.injective
      ((DFunLike.congr_fun h _).trans ((hi x).trans (DFunLike.congr_fun l' t).symm))
    exact (DFunLike.congr_fun s (i x)).symm.trans
      ((congrArg (c _).y eq).trans (DFunLike.congr_fun v' t))
  have bij : Function.Bijective F := by
    constructor
    · intro x y h
      obtain ⟨j,s,_⟩ := hit {x,y} ∅
      obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp (s (by simp : x ∈ ({x,y} : Finset X)))
      obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp (s (by simp : y ∈ ({(c j).x p,y} : Finset X)))
      rw [agree,agree] at h
      exact congrArg _ ((c j).y.injective h)
    · intro y
      obtain ⟨j,_,s⟩ := hit ∅ {y}
      obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp (s (Finset.mem_singleton_self y))
      exact ⟨_,agree j p⟩
  let E := Equiv.ofBijective F bij
  refine ⟨⟨E,fun {_} A t => ⟨preserves (M := M) (N := N) (ξ := ξ) (l := l) (v := v)
    (f := f) (g := g) E (fun s => ?_),fun h => ?_⟩⟩,?_⟩
  · obtain ⟨j,sj,_⟩ := hit s ∅
    exact ⟨c j,sj,agree j⟩
  · have back := preserves (M := N) (N := M) (ξ := ξ) (l := v) (v := l)
      (f := g) (g := f) E.symm (fun s => by
        obtain ⟨j,_,sj⟩ := hit ∅ s
        exact ⟨(c j).flip,sj,fun t => E.symm_apply_eq.mpr (agree j t).symm⟩) h
    rw [show (t.trans E.toEmbedding).trans E.symm.toEmbedding = t from
      Function.Embedding.ext fun j => E.symm_apply_apply (t j)] at back
    exact back
  · change f.trans E.toEmbedding = g
    refine Eq.trans (congrArg (·.trans E.toEmbedding) (c 0).src.symm) (Eq.trans ?_ (c 0).dst)
    exact Function.Embedding.ext fun t => agree 0 ((c 0).root t)

end Twin

variable [Countable X] [Countable Y]

theorem iso_of_determining (a : M.Receiver ξ l) (b : N.Receiver ξ v)
    {d : Block r ξ} {f g} (x : M.Displays l d f) (y : N.Displays v d g)
    (s : M.Determines ξ l f) (t : N.Determines ξ v g) :
    ∃ e : Iso M N, f.trans e.toEquiv.toEmbedding = g := by
  refine Twin.iso a.toLegal b.toLegal ?_ ?_ ⟨_,_,_,_,x,y,Function.Embedding.refl _,rfl,rfl⟩
  · intro p m c z i o h e
    exact b.receive p.right (M.admitted o.1) h (h.fixed_comp.mp
      (s.fixed (p.root.trans i) o ((congrArg (p.root.trans ·) e).trans p.src))).1
  · intro p m c z i o h e
    exact a.receive p.right (N.admitted o.1) h (h.fixed_comp.mp
      (t.fixed (p.root.trans i) o ((congrArg (p.root.trans ·) e).trans p.src))).1

theorem iso_of_bounded {K : ℕ∞} (a : M.BoundedReceiver ξ l K) (b : N.BoundedReceiver ξ v K) :
    Nonempty (Iso M N) := by
  let A : Block 0 ξ :=
    (Uniform.departing (Fin 0) 1 (Order.lt_succ ξ)).project ξ (Order.le_succ ξ)
  obtain ⟨f,left⟩ := a.empty A
  obtain ⟨g,right⟩ := b.empty A
  obtain ⟨e,_⟩ := Twin.iso a.toLegal b.toLegal (f := f) (g := g)
    (fun p _ _ _ _ h k _ => b.receive p.right (M.admitted h.1) k (a.bound h))
    (fun p _ _ _ _ h k _ => a.receive p.right (N.admitted h.1) k (b.bound h))
    ⟨_,A,_,_,left,right,Function.Embedding.refl _,rfl,rfl⟩
  exact ⟨e⟩

end VCSimpler.FO.Intrinsic.System
