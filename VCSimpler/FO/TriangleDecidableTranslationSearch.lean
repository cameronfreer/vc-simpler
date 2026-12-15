module

public import VCSimpler.FO.TriangleDecidableLiteralsBounds
public import VCSimpler.FO.TriangleEffectiveTestsTheory
public import TauCeti.Computability.Primrec.List

/-! # Bounded search for paired T2 translations

Starting with the possible leaves, grow a list of paired entries by one
constructor per round. The second component of the graph formula code
bounds the constructor depth of a closed output. This works even for
programs with stack underflow or mismatched arities.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph Auxiliary.EffectiveDiagram
open Auxiliary.EffectiveDiagram (Symbol tuples primrec_tuples)
open EffectiveSearch (axiomCodes)
open Primrec (fst snd const to₂ list_map list_flatMap list_product list_append list_cons)

namespace Translate

/-- The equality case uses the two components of `p.2` as slot indices. -/
def leavesAt (p : ℕ × Symbol) : List Entry :=
  zero p.1 :: leaf (1,p.1,p.2,[]) ::
    (tuples p.1 p.2.1).map fun x => leaf (2,p.1,p.2,x)

def leaves (b : ℕ) : List Entry :=
  let l := List.range (b+1)
  (l ×ˢ (l ×ˢ l)).flatMap leavesAt

def grow (b : ℕ) (l : List Entry) : List Entry :=
  (leaves b ++ (l ×ˢ l).map (Function.uncurry combine) ++
    l.map fun a => quantify (a.1 - 1) a).filter fun a => a.2.2.unpair.2 ≤ b

/-- Start with leaves at depth zero. Each round discards entries whose graph
code has a second component larger than `b`. -/
def table (b d : ℕ) : List Entry := (grow b)^[d+1] []

theorem prim_leavesAt : Primrec leavesAt :=
  list_cons.comp (prim_zero.comp fst)
    (list_cons.comp (prim_leaf.comp ((const 1).pair (fst.pair (snd.pair (const [])))))
      (list_map (primrec_tuples.comp fst (fst.comp snd))
        (to₂ (prim_leaf.comp ((const 2).pair
          ((fst.comp fst).pair ((snd.comp fst).pair snd)))))))

theorem prim_leaves : Primrec leaves := by
  have h := Primrec.list_range.comp Primrec.succ
  exact list_flatMap (list_product.comp h (list_product.comp h h)) (prim_leavesAt.comp snd).to₂

theorem prim_grow : Primrec₂ grow := by
  have small : PrimrecRel fun (a : Entry) (b : ℕ) => a.2.2.unpair.2 ≤ b :=
    Primrec.nat_le.comp (snd.comp (Primrec.unpair.comp (snd.comp (snd.comp fst)))) snd
  exact to₂ (small.listFilter.comp
    (list_append.comp (list_append.comp (prim_leaves.comp fst)
      (list_map (list_product.comp snd snd)
        (to₂ (prim_combine.comp (fst.comp snd) (snd.comp snd)))))
      (list_map snd (to₂ (prim_quantify.comp
        (Primrec.nat_sub.comp (fst.comp snd) (const 1)) snd)))) fst)

theorem prim_table : Primrec₂ table :=
  to₂ (Primrec.nat_iterate (h := fun p => grow p.1) (Primrec.succ.comp snd) (const [])
    (prim_grow.comp (fst.comp fst) snd).to₂)

private theorem mem_grow {a : Entry} {b : ℕ} {l : List Entry} :
    a ∈ grow b l ↔
      ((a ∈ leaves b ∨ ∃ u ∈ l, ∃ v ∈ l, combine u v = a) ∨
        ∃ u ∈ l, quantify (u.1 - 1) u = a) ∧ a.2.2.unpair.2 ≤ b := by
  simp [grow, Function.uncurry, and_assoc, or_and_right, or_assoc]

/-- A program producing a single entry independently of the rest of the stack. -/
private def Pushes (a : Entry) : Prop := ∃ p : Program, ∀ s, p.foldr step s = a :: s

private theorem pushes_leaves {b : ℕ} {a : Entry} (h : a ∈ leaves b) : Pushes a := by
  obtain ⟨⟨n,r⟩,_,h⟩ := List.mem_flatMap.mp h
  simp only [leavesAt,List.mem_cons,List.mem_map] at h
  rcases h with rfl | rfl | ⟨x,_,rfl⟩
  · exact ⟨[(0,n,(0,0),[])],fun s => by simp [step,leaf]⟩
  · exact ⟨[(1,n,r,[])],fun s => by simp [step]⟩
  · exact ⟨[(2,n,r,x)],fun s => by simp [step]⟩

private theorem pushes_grow {b : ℕ} {l : List Entry} (hl : ∀ a ∈ l, Pushes a) :
    ∀ a ∈ grow b l, Pushes a := by
  intro a ha
  rcases (mem_grow.mp ha).1 with (h | ⟨u,hu,v,hv,rfl⟩) | ⟨u,hu,rfl⟩
  · exact pushes_leaves h
  · obtain ⟨p,hp⟩ := hl u hu
    obtain ⟨q,hq⟩ := hl v hv
    exact ⟨(3,0,(0,0),[]) :: (p ++ q),fun s => by simp [hp,hq,step,peek]⟩
  · obtain ⟨p,hp⟩ := hl u hu
    exact ⟨(4,u.1-1,(0,0),[]) :: p,fun s => by simp [hp,step,peek]⟩

theorem table_sound {b d : ℕ} {a : Entry} (h : a ∈ table b d) :
    ∃ p, output p = a := by
  have aux (k : ℕ) : ∀ e ∈ (grow b)^[k] [], Pushes e := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact pushes_grow ih
  obtain ⟨p,hp⟩ := aux (d+1) a h
  exact ⟨p,by rw [output,hp]; rfl⟩

private theorem imp_lt (x y : ℕ) :
    x.unpair.2 < (FormulaCode.imp x y).unpair.2 ∧
    y.unpair.2 < (FormulaCode.imp x y).unpair.2 := by
  let len := fun k => (Denumerable.ofNat (List ℕ) k).length
  have h : len (FormulaCode.imp x y).unpair.2 = len x.unpair.2 + len y.unpair.2 + 1 := by
    simp [len,FormulaCode.imp_def]
  obtain ⟨hx,hy⟩ := LiteralBounds.imp x y
  exact ⟨hx.lt_of_ne (fun e => by have := congrArg len e; omega),
    hy.lt_of_ne (fun e => by have := congrArg len e; omega)⟩

/-- The arity may increase by one when descending under a binder.
The sum of the arity and the remaining depth stays within the initial budget. -/
private def Covered (a : Entry) : Prop :=
  ∀ b d : ℕ, a.1 + d ≤ b → a.2.2.unpair.2 ≤ d → a ∈ table b d

private theorem covered_of_leaf {a : Entry}
    (h : ∀ b, a.1 ≤ b → a.2.2.unpair.2 ≤ b → a ∈ leaves b) : Covered a := by
  intro b d hn hc
  have hd : a.2.2.unpair.2 ≤ b := by omega
  rw [table,Function.iterate_succ_apply']
  exact mem_grow.mpr ⟨.inl (.inl (h b (by omega) hd)),hd⟩

private theorem leavesAt_subset {b n : ℕ} {r : Symbol} (hn : n ≤ b)
    (hi : r.1 ≤ b) (hj : r.2 ≤ b) : leavesAt (n,r) ⊆ leaves b := by
  intro a ha
  refine List.mem_flatMap.mpr ⟨(n,r),?_,ha⟩
  cases r
  simpa using And.intro hn (And.intro hi hj)

private theorem covered_zero (n : ℕ) : Covered (zero n) := by
  apply covered_of_leaf
  intro b hn _
  exact leavesAt_subset (r := (0,0)) hn (Nat.zero_le _) (Nat.zero_le _) List.mem_cons_self

private theorem covered_leaf (o : Op) : Covered (leaf o) := by
  rcases o with ⟨t,n,r,x⟩
  unfold leaf
  dsimp only
  split
  · rename_i h
    apply covered_of_leaf
    intro b hn _
    apply leavesAt_subset (n := n) (r := r) hn (h.2.1.le.trans hn) (h.2.2.le.trans hn)
    exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (by simp [leaf,h.2.1,h.2.2])))
  split
  · rename_i h
    apply covered_of_leaf
    intro b hn hc
    obtain ⟨hi,hj⟩ := literal_bounds (r := r) h.2.1 h.2.2
    apply leavesAt_subset (n := n) (r := r) hn (hi.trans hc) (hj.trans hc)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨x,h.2.2,by simp [leaf,h.2.1,h.2.2]⟩))
  exact covered_zero _

private theorem covered_combine {a c : Entry} (ha : Covered a) (hc : Covered c) :
    Covered (combine a c) := by
  unfold combine
  split
  · rename_i he
    intro b d hn ht
    change a.1 + d ≤ b at hn
    change (FormulaCode.imp a.2.2 c.2.2).unpair.2 ≤ d at ht
    obtain ⟨hl,hr⟩ := imp_lt a.2.2 c.2.2
    cases d with
    | zero => omega
    | succ d =>
      rw [table,Function.iterate_succ_apply']
      exact mem_grow.mpr ⟨.inl (.inr ⟨a,ha b d (by omega) (by omega),
        c,hc b d (by omega) (by omega),by rw [combine,ite_eq_left he]⟩),
        ht.trans (by omega)⟩
  exact covered_zero _

private theorem covered_quantify (n : ℕ) {a : Entry} (ha : Covered a) :
    Covered (quantify n a) := by
  unfold quantify
  split
  · rename_i he
    intro b d hn ht
    change n + d ≤ b at hn
    change (FormulaCode.all (FormulaCode.imp (centerCode (n+1) n) a.2.2)).unpair.2 ≤ d at ht
    have h := ((LiteralBounds.imp (centerCode (n+1) n) a.2.2).2.trans_lt
      (LiteralBounds.all _)).trans_le ht
    cases d with
    | zero => omega
    | succ d =>
      rw [table,Function.iterate_succ_apply']
      refine mem_grow.mpr ⟨.inr ⟨a,ha b d (by omega) (by omega),?_⟩,ht.trans (by omega)⟩
      rw [show a.1 - 1 = n by omega,quantify,ite_eq_left he]
  exact covered_zero _

private theorem covered_peek {l : List Entry} (h : ∀ a ∈ l, Covered a) :
    Covered (peek l) := by
  cases l with
  | nil => exact covered_zero 0
  | cons a l => exact h a List.mem_cons_self

private theorem covered_stack (p : Program) : ∀ a ∈ p.foldr step [], Covered a := by
  induction p with
  | nil => simp
  | cons o p ih =>
    rw [List.foldr_cons]
    generalize p.foldr step [] = l at *
    have ht : ∀ a ∈ l.tail, Covered a := fun a h => ih a (List.mem_of_mem_tail h)
    unfold step
    split
    · exact List.forall_mem_cons.mpr
        ⟨covered_combine (covered_peek ih) (covered_peek ht),
          fun a h => ht a (List.mem_of_mem_tail h)⟩
    split
    · exact List.forall_mem_cons.mpr ⟨covered_quantify _ (covered_peek ih),ht⟩
    exact List.forall_mem_cons.mpr ⟨covered_leaf _,ih⟩

/-- The graph code alone bounds the search for all its closed input pairs. -/
theorem mem_table_iff (x y : ℕ) :
    (0,x,y) ∈ table y.unpair.2 y.unpair.2 ↔ ∃ p, output p = (0,x,y) := by
  refine ⟨table_sound,?_⟩
  rintro ⟨p,hp⟩
  have h : Covered (output p) := covered_peek (covered_stack p)
  rw [hp] at h
  exact h _ _ (Nat.zero_add _).le le_rfl

end Translate

open Translate

/-- A primitive recursive test on the auxiliary codes suffices to recognize
the exact image under the paired translation, including rejection of
malformed graph codes. -/
theorem primrec_translated {S : Auxiliary.lang.Theory} (h : PrimrecPred (axiomCodes S)) :
    PrimrecPred (axiomCodes (translated S)) := by
  have test : PrimrecRel fun (a : Entry) (y : ℕ) =>
      a.1 = 0 ∧ axiomCodes S a.2.1 ∧ a.2.2 = y :=
    (Primrec.eq.comp (fst.comp fst) (const 0)).and
      ((h.comp (fst.comp (snd.comp fst))).and (Primrec.eq.comp (snd.comp (snd.comp fst)) snd))
  have b := snd.comp Primrec.unpair
  apply (test.exists_mem_list.comp (prim_table.comp b b) Primrec.id).of_eq
  intro y
  constructor
  · rintro ⟨⟨n,x,z⟩,hm,hn,⟨φ,hφ,hx⟩,hz⟩
    change n = 0 at hn
    change φ.code = x at hx
    change z = y at hz
    subst n x z
    obtain ⟨p,hp⟩ := (mem_table_iff _ _).mp hm
    have hg := output_sound p
    rw [hp] at hg
    obtain ⟨_,ψ,_,hy,_⟩ := hg
    change ψ.code = y at hy
    exact ⟨ψ,⟨φ,hφ,p,by rw [hy]; exact hp⟩,hy⟩
  · rintro ⟨ψ,⟨φ,hφ,p,hp⟩,rfl⟩
    exact ⟨(0,φ.code,ψ.code),(mem_table_iff _ _).mpr ⟨p,hp⟩,rfl,⟨φ,hφ,rfl⟩,rfl⟩

end VCSimpler.FO.TriangleGraph.EffectiveTests
