module

public import VCSimpler.FO.Height
public import Mathlib.Data.Nat.Pairing

/-! # A countable system at every countable stage

We can meet *all* admitted requests, with no bound on the number
of extra points used to finish an amalgam. -/

@[expose] public section

namespace VCSimpler.FO.Intrinsic.Generic

open Chart Ordinal

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {ξ : Ordinal.{0}} {a n m k : ℕ}

structure Node (ξ : Ordinal.{0}) where
  n : ℕ
  c : Block n ξ
  ok : Admitted n (zero c)

structure Prefix (P Q : Node ξ) : Prop where
  size : P.n ≤ Q.n
  emb : P.c.Embeds Q.c (Fin.castLEEmb size)

theorem Prefix.refl (P : Node ξ) : Prefix P P := by
  refine ⟨le_rfl,?_⟩
  rw [show Fin.castLEEmb (le_refl P.n) = Function.Embedding.refl _ by ext; rfl]
  exact ⟨by simp,by simp,by simp,fun _ => rfl⟩

theorem Prefix.trans {P Q R : Node ξ} (h : Prefix P Q) (g : Prefix Q R) : Prefix P R :=
  ⟨h.size.trans g.size,h.emb.comp g.emb⟩

/-- Amalgamate and put the old node first, so all its addresses are permanent. -/
theorem extend (P : Node ξ) {A : Block a ξ} {f : Fin a ↪ Fin P.n}
    {D : Block (a+k) ξ} (ad : Admitted _ (zero D)) (h : A.Embeds P.c f)
    (d : A.Embeds D (Fin.castAddEmb k)) (pos : 0 < k) :
    ∃ Q, Prefix P Q ∧ P.n < Q.n ∧ ∃ g : Fin (a+k) ↪ Fin Q.n,
      D.Embeds Q.c g ∧ ∀ i, (g (Fin.castAdd k i)).val = (f i).val := by
  have bound : a ≤ P.n := by simpa using Fintype.card_le_of_embedding f
  suffices ex : ∃ t, ∃ (H : Block t ξ) (u : Fin P.n ↪ Fin t) (v : Fin (a+k) ↪ Fin t),
      P.n < t ∧ Admitted _ (zero H) ∧ P.c.Embeds H u ∧ D.Embeds H v ∧
      ∀ i, v (Fin.castAdd k i) = u (f i) by
    obtain ⟨t,H,u,v,big,adm,left,right,eq⟩ := ex
    obtain ⟨p,e,front⟩ := enumerate_node u
    have sz : P.n+p = t := by simpa using Fintype.card_congr e
    subst t
    have back := H.reindex_embeds e
    have old := left.comp (back.inverse e)
    have agree : u.trans e.symm.toEmbedding = Fin.castLEEmb big.le :=
      Function.Embedding.ext fun j => e.symm_apply_eq.mpr (front j).symm
    rw [agree] at old
    refine ⟨⟨_,_,hereditary adm (System.emb_project back bot_le)⟩,⟨big.le,old⟩,big,
      v.trans e.symm.toEmbedding,right.comp (back.inverse e),fun j => ?_⟩
    change (e.symm (v (Fin.castAdd k j))).val = _
    rw [eq,← front,e.symm_apply_apply]
    rfl
  rcases bound.eq_or_lt with eq|lt
  · subst a
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
    refine ⟨_,D,e.symm.toEmbedding.trans (Fin.castAddEmb k),Function.Embedding.refl _,
      Nat.lt_add_of_pos_right pos,ad,(h.inverse e).comp d,?_,?_⟩
    · exact ⟨by simp,by simp,by simp,fun _ => rfl⟩
    · intro j
      exact congrArg (Fin.castAdd k) (e.symm_apply_apply j).symm
  let p := FO.placement f k False
  obtain ⟨t,H,u,ok,left,right,_⟩ := amalgamate p (by omega) (by omega) P.ok ad h d
  have big : P.n+k ≤ t := by simpa using Fintype.card_le_of_embedding u
  exact ⟨t,H,_,_,by omega,ok,left,right,fun i => congrArg u (donor_left f k i)⟩

abbrev Task (ξ : Ordinal.{0}) := Σ a : ℕ, Σ k : ℕ, Block (a+k) ξ × (Fin a → ℕ)

namespace Task

def Ready (q : Task ξ) (P : Node ξ) :=
  0 < q.2.1 ∧ Admitted _ (zero q.2.2.1) ∧ ∃ (A : Block q.1 ξ) (f : Fin q.1 ↪ Fin P.n),
    A.Embeds P.c f ∧ A.Embeds q.2.2.1 (Fin.castAddEmb q.2.1) ∧ ∀ i, (f i).val = q.2.2.2 i

def Done (q : Task ξ) (P : Node ξ) :=
  ∃ g : Fin (q.1 + q.2.1) ↪ Fin P.n, q.2.2.1.Embeds P.c g ∧
    ∀ i, (g (Fin.castAdd q.2.1 i)).val = q.2.2.2 i

theorem mono {q : Task ξ} {P Q : Node ξ} (r : Ready q P) (h : Prefix P Q) : Ready q Q := by
  obtain ⟨pos,ok,A,f,t,u,e⟩ := r
  exact ⟨pos,ok,A,f.trans _,t.comp h.emb,u,e⟩

end Task

noncomputable def point (ξ : Ordinal.{0}) : Block 1 ξ :=
  (Uniform.departing (Fin 1) 1 (Order.lt_succ ξ)).project ξ (Order.le_succ ξ)

theorem grow (P : Node ξ) : ∃ Q, Prefix P Q ∧ P.n < Q.n := by
  let f : Fin 0 ↪ Fin P.n := ⟨Fin.elim0,Function.injective_of_subsingleton _⟩
  have cl : P.c.tables.closed (carrier f) := by simpa [carrier] using P.c.tables.empty_closed
  let A := P.c.restrict f cl
  have d : A.Embeds (point ξ) (Fin.castAddEmb 1) := by
    refine ⟨?_,?_,fun _ x => Fin.elim0 x,fun x => Fin.elim0 x⟩
    · intro S
      rw [show S = ∅ from Subsingleton.elim ..,Finset.map_empty]
      exact iff_of_true A.tables.empty_closed (point ξ).tables.empty_closed
    · intro S T
      rw [show S = T from Subsingleton.elim ..]
      exact iff_of_true (A.tables.order.le_refl _) ((point ξ).tables.order.le_refl _)
  obtain ⟨Q,p,b,_⟩ := extend P (k := 1) (D := point ξ) (admitted_singleton _)
    (P.c.restrict_embeds f cl) d (by decide)
  exact ⟨Q,p,b⟩

structure Chain (ξ : Ordinal.{0}) where
  node : ℕ → Node ξ
  inc (i j) : i ≤ j → Prefix (node i) (node j)
  grows (i) : i ≤ (node i).n
  serve (i) (q : Task ξ) : q.Ready (node i) → ∃ j, q.Done (node j)

theorem chain (hξ : ξ < ω₁) : Nonempty (Chain ξ) := by
  classical
  have ct (n) := Chart.countable_at ξ hξ n
  let en := Encodable.ofCountable (Task ξ)
  let nil : Task ξ := ⟨0,1,point ξ,Fin.elim0⟩
  let q (n : ℕ) := (en.decode n.unpair.1).getD nil
  have step (i : ℕ) (P : Node ξ) : ∃ Q, Prefix P Q ∧ P.n < Q.n ∧ ((q i).Ready P → (q i).Done Q) := by
    by_cases ready : (q i).Ready P
    · obtain ⟨pos,ok,_,_,a,d,e⟩ := ready
      obtain ⟨Q,p,b,g,u,v⟩ := extend P ok a d pos
      exact ⟨Q,p,b,fun _ => ⟨g,u,fun x => (v x).trans (e x)⟩⟩
    · obtain ⟨Q,p,b⟩ := grow P
      exact ⟨Q,p,b,fun r => (ready r).elim⟩
  let P : ℕ → Node ξ := Nat.rec ⟨1,point ξ,admitted_singleton _⟩ (fun i prev => (step i prev).choose)
  have nextNode (i : ℕ) : Prefix (P i) (P (i+1)) ∧ (P i).n < (P (i+1)).n ∧
      ((q i).Ready (P i) → (q i).Done (P (i+1))) := (step i (P i)).choose_spec
  have inc (i j : ℕ) (le : i ≤ j) : Prefix (P i) (P j) := by
    induction j, le using Nat.le_induction with
    | base => exact Prefix.refl _
    | succ j _ ih => exact ih.trans (nextNode j).1
  refine ⟨P,inc,?_,?_⟩
  · intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (nextNode i).2.1)
  · intro i r ready
    let j := Nat.pair (en.encode r) i
    have eq : q j = r := by simp [q,j,en.encodek]
    exact ⟨j+1,eq ▸ (nextNode j).2.2 (eq ▸ Task.mono ready (inc i j (Nat.right_le_pair ..)))⟩

namespace Chain

variable (T : Chain ξ)

def addr (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

def Names (b : Block n 0) (f : Fin n ↪ ℕ) : Prop :=
  ∃ i, ∃ u : Fin n ↪ Fin (T.node i).n, b.Embeds (zero (T.node i).c) u ∧ u.trans (addr _) = f

theorem at_larger {b : Block n 0} {i j} {u : Fin n ↪ Fin (T.node i).n}
    (h : b.Embeds (zero (T.node i).c) u) (le : i ≤ j) :
    b.Embeds (zero (T.node j).c) (u.trans (Fin.castLEEmb (T.inc i j le).size)) :=
  h.comp (System.emb_project (T.inc i j le).emb bot_le)

def system : System ℕ where
  names := T.Names
  cover S := by
    let j := S.sup id + 1
    refine ⟨_,zero (T.node j).c,addr _,⟨j,Function.Embedding.refl _,?_,rfl⟩,?_⟩
    · exact ⟨by simp,by simp,by simp,fun _ => rfl⟩
    · intro x hx
      have small : x < (T.node j).n := lt_of_lt_of_le
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)) (T.grows j)
      exact Finset.mem_map.mpr ⟨⟨x,small⟩,Finset.mem_univ _,rfl⟩
  admitted := by
    rintro _ _ _ ⟨i,_,emb,_⟩
    exact hereditary (T.node i).ok emb
  nested := by
    rintro n m b c _ _ ⟨i,u,h,rfl⟩ ⟨j,v,k,rfl⟩ sub
    let r := max i j
    let u' := u.trans (Fin.castLEEmb (T.inc i r (le_max_left ..)).size)
    let v' := v.trans (Fin.castLEEmb (T.inc j r (le_max_right ..)).size)
    have small : carrier u' ⊆ carrier v' := by
      refine (Finset.map_subset_map (f := addr _)).mp ?_
      unfold carrier
      rw [Finset.map_map,Finset.map_map]
      exact sub
    obtain ⟨f,emb,e⟩ := factor_map (T.at_larger h (le_max_left i j))
      (T.at_larger k (le_max_right i j)) small
    exact ⟨f,emb,congrArg (fun w => w.trans (addr _)) e⟩
  restrict := by
    rintro n m b c f _ ⟨j,u,h,rfl⟩ t
    exact ⟨j,f.trans u,t.comp h,rfl⟩

noncomputable def label (x : ℕ) : Stamp :=
  (T.node (x+1)).c.label ⟨x,(Nat.lt_succ_self x).trans_le (T.grows _)⟩

theorem label_at (i : ℕ) (x : Fin (T.node i).n) : T.label x.val = (T.node i).c.label x := by
  let r := max (x.val+1) i
  have l := T.inc (x.val+1) r (le_max_left ..)
  have h := T.inc i r (le_max_right ..)
  exact (l.emb.label ⟨x.val,(Nat.lt_succ_self _).trans_le (T.grows _)⟩).trans
    (h.emb.label x).symm

theorem node_display (j : ℕ) :
    T.system.Displays T.label (T.node j).c (addr _) :=
  ⟨⟨j,Function.Embedding.refl _,⟨by simp,by simp,by simp,fun _ => rfl⟩,rfl⟩,T.label_at j⟩

theorem legal : T.system.Legal ξ T.label := by
  refine ⟨fun x => (T.node (x+1)).c.visible _,?_⟩
  rintro n b _ ⟨j,u,h,rfl⟩ β lt
  have cl := (h.closed _).mp b.tables.univ_closed
  have t : b.tables = ((T.node j).c.restrict u cl).tables := h.tables_eq
  have l : T.label ∘ (u.trans (addr _)) = ((T.node j).c.restrict u cl).label :=
    funext fun i => T.label_at j (u i)
  rw [t,l]
  have atPoint (i) := congrFun l i
  simp only [Function.comp_apply] at atPoint
  simp only [atPoint]
  exact ((T.node j).c.restrict u cl).blocks β lt

theorem indexed {A : Block a ξ} {D : Block (a+k) ξ} {f : Fin a ↪ ℕ}
    (o : T.system.Displays T.label A f) (ok : Admitted _ (zero D))
    (h : A.Embeds D (Fin.castAddEmb k)) :
    ∃ g, T.system.Displays T.label D g ∧ (Fin.castAddEmb k).trans g = f := by
  by_cases zeroK : k = 0
  · subst k
    have idh : A.Embeds D (Equiv.refl _).toEmbedding := h
    exact ⟨_,o.restrict (idh.inverse _),rfl⟩
  obtain ⟨j,u,t,eq⟩ := o.1
  have labels (x) : A.label x = (T.node j).c.label (u x) :=
    (o.2 x).symm.trans ((congrArg T.label (DFunLike.congr_fun eq x).symm).trans (T.label_at j _))
  let q : Task ξ := ⟨a,k,D,f⟩
  have ready : q.Ready (T.node j) :=
    ⟨Nat.pos_of_ne_zero zeroK,ok,A,u,⟨t.closed,t.order,t.row,labels⟩,h,DFunLike.congr_fun eq⟩
  obtain ⟨i,v,hv,e⟩ := T.serve j q ready
  exact ⟨_,(T.node_display i).restrict hv,Function.Embedding.ext e⟩

theorem all_extensions {A : Block a ξ} {D : Block m ξ} {f : Fin a ↪ ℕ} {i : Fin a ↪ Fin m}
    (o : T.system.Displays T.label A f) (ok : Admitted _ (zero D)) (h : A.Embeds D i) :
    ∃ g, T.system.Displays T.label D g ∧ i.trans g = f := by
  obtain ⟨k,e,eq⟩ := enumerate_node i
  have front : i.trans e.symm.toEmbedding = Fin.castAddEmb k :=
    Function.Embedding.ext fun j => e.symm_apply_eq.mpr (eq j).symm
  have back := D.reindex_embeds e
  have fits := h.comp (back.inverse e)
  rw [front] at fits
  obtain ⟨g,hg,r⟩ := T.indexed o (hereditary ok (System.emb_project back bot_le)) fits
  refine ⟨_,hg.restrict (back.inverse e),?_⟩
  change (i.trans e.symm.toEmbedding).trans g = f
  rw [front,r]

end Chain

theorem exists_receiver (hξ : ξ < ω₁) : ∃ M : System ℕ, M.Reaches ξ := by
  obtain ⟨T⟩ := chain hξ
  exact ⟨T.system,T.label,T.legal,fun root ok fits _ => T.all_extensions root ok fits⟩

theorem cofinal_heights (hξ : ξ < ω₁) :
    ∃ (M : System ℕ) (ρ : Ordinal.{0}), ξ ≤ ρ ∧ ρ < ω₁ ∧
      M.Reaches ρ ∧ ¬ M.Reaches (Order.succ ρ) := by
  obtain ⟨M,h⟩ := exists_receiver hξ
  obtain ⟨ρ,b,r,s⟩ := M.last_stage
  exact ⟨M,ρ,le_of_not_gt fun lt => s (h.below (Order.succ_le_of_lt lt)),b,r,s⟩

end VCSimpler.FO.Intrinsic.Generic
