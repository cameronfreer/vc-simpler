module

public import VCSimpler.FO.TriangleComputeData
public import VCSimpler.FO.TriangleComputeVectors
public import VCSimpler.FO.TriangleEffectiveTestsEdges
import Mathlib.Data.List.GetD

/-! # Primitive recursive safety checks for the finite triangle construction -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame.Effective

open Primrec

variable {α β : Type} [Primcodable α] [Primcodable β]

private theorem memPR {x : α → β} {l : α → List β} (hx : Primrec x) (hl : Primrec l) :
    PrimrecPred fun a => x a ∈ l a :=
  ((Primrec.eq (α := β)).exists_mem_list.comp hl hx).of_eq fun _ => by simp

private theorem matePR : Primrec mate :=
  fst.pair (Primrec.not.comp snd)

/-- Adjacency also includes the implicit partner of each tip. -/
theorem prim_adj : PrimrecPred fun p : Edges × Dot × Dot => (tips p.1).Adj p.2.1 p.2.2 := by
  have a : Primrec fun p : Edges × Dot × Dot => p.2.1 := fst.comp snd
  have b : Primrec fun p : Edges × Dot × Dot => p.2.2 := snd.comp snd
  exact (Primrec.eq.comp b (matePR.comp a)).or (((Primrec.eq.comp a b).not).and
    ((memPR (a.pair b) fst).or (memPR (b.pair a) fst)))

namespace Safety

private theorem adjPR {E : α → Edges} {a b : α → Dot}
    (he : Primrec E) (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => (tips (E x)).Adj (a x) (b x) :=
  prim_adj.comp (he.pair (ha.pair hb))

private theorem linkPR {E : α → Edges} {k i j : α → ℕ} {a b : α → Dot}
    (he : Primrec E) (hk : Primrec k) (hi : Primrec i) (hj : Primrec j)
    (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => Links (TrianglePattern.Adj (k x) (i x) (j x))
      {z | (tips (E x)).Adj (a x) z} {z | (tips (E x)).Adj (mate (a x)) z}
      (b x) (mate (b x)) := by
  have s := EffectiveTests.prim_single hk hi hj
  have A := adjPR he ha hb
  have B := adjPR he ha (matePR.comp hb)
  have C := adjPR he (matePR.comp ha) hb
  have D := adjPR he (matePR.comp ha) (matePR.comp hb)
  have one := (A.and (B.not.and (C.not.and D.not))).or
    ((B.and (A.not.and (C.not.and D.not))).or
      ((C.and (D.not.and (A.not.and B.not))).or (D.and (C.not.and (A.not.and B.not)))))
  have two := (A.and (D.and (B.not.and C.not))).or (B.and (C.and (A.not.and D.not)))
  apply ((s.and one).or (s.not.and two)).of_eq
  intro x
  by_cases h : TrianglePattern.Adj (k x) (i x) (j x) <;> simp [Links,h]

private theorem allPR {l : α → List β} {p : α → β → Prop}
    (hl : Primrec l) (hp : PrimrecPred fun x : α × β => p x.1 x.2) :
    PrimrecPred fun a => ∀ b ∈ l a, p a b :=
  (PrimrecRel.forall_mem_list (PrimrecRel.swap (r := p) hp)).comp hl Primrec.id

private theorem impPR {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a => p a → q a :=
  (hp.not.or hq).of_eq fun _ => imp_iff_not_or.symm

private def fibre (o : ℕ → ℕ) (n : ℕ) (E : Edges) :=
  ∀ a ∈ boundedDots n, ∀ b ∈ boundedDots n, o a.1 = o b.1 → (tips E).Adj a b → b = mate a

private def noTriangles (n : ℕ) (E : Edges) :=
  ∀ a ∈ boundedDots n, ∀ b ∈ boundedDots n, ∀ c ∈ boundedDots n, ¬ Tri (tips E) a b c

private theorem fibrePR {o : ℕ → ℕ} (ho : Primrec o) {n : α → ℕ} {E : α → Edges}
    (hn : Primrec n) (he : Primrec E) : PrimrecPred fun p => fibre o (n p) (E p) := by
  unfold fibre
  apply allPR (prim_boundedDots.comp hn)
  apply allPR (prim_boundedDots.comp (hn.comp fst))
  exact impPR (Primrec.eq.comp (ho.comp (fst.comp (snd.comp fst))) (ho.comp (fst.comp snd)))
    (impPR (adjPR (he.comp (fst.comp fst)) (snd.comp fst) snd)
      (Primrec.eq.comp snd (matePR.comp (snd.comp fst))))

private theorem noTrianglesPR {n : α → ℕ} {E : α → Edges} (hn : Primrec n) (he : Primrec E) :
    PrimrecPred fun p => noTriangles (n p) (E p) := by
  unfold noTriangles
  apply allPR (prim_boundedDots.comp hn)
  apply allPR (prim_boundedDots.comp (hn.comp fst))
  apply allPR (prim_boundedDots.comp (hn.comp (fst.comp fst)))
  have e : Primrec fun p : ((α × Dot) × Dot) × Dot => E p.1.1.1 :=
    he.comp (fst.comp (fst.comp fst))
  have a : Primrec fun p : ((α × Dot) × Dot) × Dot => p.1.1.2 := snd.comp (fst.comp fst)
  exact ((adjPR e a (snd.comp fst)).and
    ((adjPR e a snd).and (adjPR e (snd.comp fst) snd))).not

private def tipAt (l : List Dot) (i : ℕ) := l.getD i (0,false)

private theorem tipAt_ofFn {k : ℕ} (a : Fin k → Dot) (i : Fin k) :
    tipAt (List.ofFn a) i.val = a i := by
  rw [tipAt,List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem allFin (k : ℕ) (P : ℕ → Prop) :
    (∀ i ∈ List.range k, P i) ↔ ∀ i : Fin k, P i.val :=
  ⟨fun b i => b _ (List.mem_range.mpr i.isLt),fun b i hi => b ⟨i,List.mem_range.mp hi⟩⟩

private theorem allVectors (n k : ℕ) (P : List Dot → Prop) :
    (∀ l ∈ vectors n k, P l) ↔
      ∀ a : Fin k → Dot, (∀ i, (a i).1 < n) → P (List.ofFn a) := by
  constructor
  · intro b a ha
    apply b
    refine mem_vectors.mpr ⟨List.length_ofFn,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' a x).mp hx
    exact ha i
  · intro b l hl
    obtain ⟨len,short⟩ := mem_vectors.mp hl
    subst k
    simpa only [List.ofFn_get] using b l.get (fun i => short _ (List.get_mem l i))

private def distinct (o : ℕ → ℕ) (k : ℕ) (l : List Dot) :=
  ∀ i ∈ List.range k, ∀ j ∈ List.range k,
    o (tipAt l i).1 = o (tipAt l j).1 → i = j

private theorem distinct_iff (o : ℕ → ℕ) (k : ℕ) (a : Fin k → Dot) :
    distinct o k (List.ofFn a) ↔ Function.Injective (fun i => o (a i).1) := by
  simp only [distinct,allFin,tipAt_ofFn,Fin.val_inj]
  exact ⟨fun b _ _ => b _ _,fun b _ _ h => b h⟩

private def pattern (E : Edges) (k : ℕ) (l : List Dot) :=
  ∀ i ∈ List.range k, ∀ j ∈ List.range k, i ≠ j →
    Links (TrianglePattern.Adj k i j)
      {x | (tips E).Adj (tipAt l i) x} {x | (tips E).Adj (mate (tipAt l i)) x}
      (tipAt l j) (mate (tipAt l j))

private def tests (o : ℕ → ℕ) (n : ℕ) (E : Edges) (P : List (List ℕ)) :=
  ∀ k ∈ List.range (n+1), 6 ≤ k → ∀ l ∈ vectors n k,
    distinct o k l → pattern E k l → l.map (o ∘ Prod.fst) ∈ P

private theorem tipAtPR {l : α → List Dot} {i : α → ℕ} (hl : Primrec l) (hi : Primrec i) :
    Primrec fun a => tipAt (l a) (i a) := (list_getD (0,false)).comp hl hi

private theorem distinctPR {o : ℕ → ℕ} (ho : Primrec o) {k : α → ℕ} {l : α → List Dot}
    (hk : Primrec k) (hl : Primrec l) : PrimrecPred fun p => distinct o (k p) (l p) := by
  unfold distinct
  apply allPR (list_range.comp hk)
  apply allPR (list_range.comp (hk.comp fst))
  have L : Primrec fun p : (α × ℕ) × ℕ => l p.1.1 := hl.comp (fst.comp fst)
  exact impPR (Primrec.eq.comp (ho.comp (fst.comp (tipAtPR L (snd.comp fst))))
    (ho.comp (fst.comp (tipAtPR L snd)))) (Primrec.eq.comp (snd.comp fst) snd)

private theorem patternPR {E : α → Edges} {k : α → ℕ} {l : α → List Dot}
    (he : Primrec E) (hk : Primrec k) (hl : Primrec l) :
    PrimrecPred fun p => pattern (E p) (k p) (l p) := by
  unfold pattern
  apply allPR (list_range.comp hk)
  apply allPR (list_range.comp (hk.comp fst))
  have L : Primrec fun p : (α × ℕ) × ℕ => l p.1.1 := hl.comp (fst.comp fst)
  exact impPR (Primrec.eq.comp (snd.comp fst) snd).not
    (linkPR (he.comp (fst.comp fst)) (hk.comp (fst.comp fst)) (snd.comp fst) snd
      (tipAtPR L (snd.comp fst)) (tipAtPR L snd))

private theorem testsPR {o : ℕ → ℕ} (ho : Primrec o) {n : α → ℕ} {E : α → Edges}
    {P : α → List (List ℕ)} (hn : Primrec n) (he : Primrec E) (hp : Primrec P) :
    PrimrecPred fun p => tests o (n p) (E p) (P p) := by
  unfold tests
  apply allPR (list_range.comp (succ.comp hn))
  apply impPR (nat_le.comp (const 6) snd)
  apply allPR (prim_vectors.comp (hn.comp fst) snd)
  have owners : Primrec fun l : List Dot => l.map (o ∘ Prod.fst) :=
    list_map Primrec.id (to₂ (ho.comp (fst.comp snd)))
  exact impPR (distinctPR ho (snd.comp fst) snd)
    (impPR (patternPR (he.comp (fst.comp fst)) (snd.comp fst) snd)
      (memPR (owners.comp snd) (hp.comp (fst.comp fst))))

private theorem correct (o : ℕ → ℕ) (n : ℕ) (E : Edges) (P : List (List ℕ)) :
    fibre o n E ∧ noTriangles n E ∧ tests o n E P ↔ Safe o (· ∈ P) n E := by
  unfold fibre noTriangles tests Safe
  simp only [mem_boundedDots,List.mem_range,Nat.lt_succ_iff,allVectors,distinct_iff,List.map_ofFn]
  simp only [pattern,
    allFin,tipAt_ofFn,ne_eq,Fin.val_inj,TrianglePattern.Single]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact ⟨fun h a b ha hb => h a ha b hb,fun h a ha b hb => h a b ha hb⟩
  · exact ⟨fun h a b c ha hb hc => h a ha b hb c hc,
      fun h a ha b hb c hc => h a b c ha hb hc⟩
  · exact ⟨fun h k lo hi => h k hi lo,fun h k hi lo => h k lo hi⟩

end Safety

open Safety in
/-- The owner map is the only computational parameter. The edge and test
tables are inputs, with no well-formedness assumptions. -/
theorem prim_safe {o : ℕ → ℕ} (ho : Primrec o) :
    PrimrecPred fun p : ℕ × Edges × List (List ℕ) => Safe o (· ∈ p.2.2) p.1 p.2.1 := by
  have e : Primrec fun p : ℕ × Edges × List (List ℕ) => p.2.1 := fst.comp snd
  exact ((fibrePR ho fst e).and ((noTrianglesPR fst e).and
    (testsPR ho fst e (snd.comp snd)))).of_eq fun p => correct o p.1 p.2.1 p.2.2

end VCSimpler.FO.TriangleGraph.Frame.Effective
