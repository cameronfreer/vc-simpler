module

public import VCSimpler.FO.TriangleEffectiveRequestsRows

/-! # Coding the hypotheses of T3 before the new test checks

The first n slots list the old tips, possibly with repetitions. Each
listed vertex must belong to an old triangle with both tips on the list.
The two masks select the neighborhoods of the proposed tips.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveRequests

open TauCeti EffectiveTests
open GraphValidity (edgeCode prim_edge)
open Auxiliary.EffectiveAge (conjCode primrec_conjCode)
open FormulaCode (primrec₂_inf primrec₂_imp primrec_not primrec_ex)
open Primrec (const fst snd)

variable {α : Type} [Primcodable α] {n m : ℕ}

/-- The partner is found on the list. Its common center with the given tip
is quantified in the next slot. -/
def closedAtCode (m n i : ℕ) :=
  FormulaCode.ex (FormulaCode.inf (centerCode (m+1) m)
    (anyCode (m+1) n fun j => triCode (m+1) m i j))

theorem prim_closedAt {m n i : α → ℕ} (hm : Primrec m) (hn : Primrec n) (hi : Primrec i) :
    Primrec fun t => closedAtCode (m t) (n t) (i t) := by
  have next := Primrec.succ.comp hm
  exact primrec_ex.comp (primrec₂_inf.comp (primrec_centerCode.comp next hm)
    (prim_any next hn (prim_tri (next.comp fst) (hm.comp fst) (hi.comp fst) snd).to₂))

theorem codes_closedAt (d : Fin n → Fin m) (hd : ∀ i, (d i).val = i.val) (i : Fin n) :
    Codes m (closedAtCode m n i) (fun _ G v =>
      ∃ o y, Owner G o ∧ Tri G o (v (d i)) y ∧ y ∈ Set.range (v ∘ d)) := by
  have partner := codes_any (n := n) (fun j => triCode (m+1) m i j)
    (fun j => fun _ G v => Tri G (v (Fin.last m)) (v (d i).castSucc) (v (d j).castSucc))
    (fun j => by
      have h := codes_tri (Fin.last m) (d i).castSucc (d j).castSucc
      simp only [Fin.val_castSucc,hd] at h
      exact h)
  refine ((codes_center (Fin.last m)).inf partner).ex.congr ?_
  intro V G v
  simp only [Fin.snoc_last,Fin.snoc_castSucc]
  constructor
  · rintro ⟨o,ho,j,h⟩
    exact ⟨o,_,ho,h,Set.mem_range_self j⟩
  · rintro ⟨o,_,ho,h,j,rfl⟩
    exact ⟨o,ho,j,h⟩

def closedTipsCode (m n : ℕ) := conjCode m n (closedAtCode m n)

theorem prim_closedTips : Primrec₂ closedTipsCode :=
  (primrec_conjCode fst snd (prim_closedAt (fst.comp fst) (snd.comp fst) snd).to₂).to₂

theorem codes_closedTips (d : Fin n → Fin m) (hd : ∀ i, (d i).val = i.val) :
    Codes m (closedTipsCode m n) (fun _ G v => ClosedTips G (Set.range (v ∘ d))) := by
  refine (codes_conj _ (fun i : Fin n => fun _ G v =>
    ∃ o y, Owner G o ∧ Tri G o (v (d i)) y ∧ y ∈ Set.range (v ∘ d))
    (codes_closedAt d hd)).congr ?_
  intro V G v
  rw [ClosedTips,Set.forall_mem_range]
  rfl

/-- Conjoin the clauses whose positions are selected by a mask. -/
def onRowCode (m n r : ℕ) (f : ℕ → ℕ) :=
  conjCode m n fun i => FormulaCode.imp (flag m (r.testBit i)) (f i)

theorem prim_onRow {m n r : α → ℕ} {f : α → ℕ → ℕ} (hm : Primrec m)
    (hn : Primrec n) (hr : Primrec r) (hf : Primrec₂ f) :
    Primrec fun t => onRowCode (m t) (n t) (r t) (f t) :=
  primrec_conjCode hm hn (primrec₂_imp.comp
    (prim_flag.comp (hm.comp fst) (Primrec.nat_testBit.comp (hr.comp fst) snd))
    (hf.comp fst snd)).to₂

theorem codes_onRow (d : Fin n → Fin m) (r : ℕ) (f : ℕ → ℕ)
    (P : ∀ V : Type, SimpleGraph V → (Fin m → V) → V → Prop)
    (h : ∀ i : Fin n, Codes m (f i) (fun V G v => P V G v (v (d i)))) :
    Codes m (onRowCode m n r f) (fun V G v => ∀ x ∈ (v ∘ d) '' row r, P V G v x) := by
  refine (codes_conj _ (fun i : Fin n => fun V G v => i ∈ row r → P V G v (v (d i)))
    (fun i => (codes_flag m (r.testBit i)).imp (h i))).congr ?_
  exact fun _ _ _ => Set.forall_mem_image.symm

def blankRowCode (m n r x : ℕ) :=
  onRowCode m n r fun i => FormulaCode.not (edgeCode m x i)

theorem prim_blankRow {m n r x : α → ℕ} (hm : Primrec m) (hn : Primrec n)
    (hr : Primrec r) (hx : Primrec x) :
    Primrec fun t => blankRowCode (m t) (n t) (r t) (x t) :=
  prim_onRow hm hn hr (primrec_not.comp (prim_edge (hm.comp fst) (hx.comp fst) snd)).to₂

theorem codes_blankRow (d : Fin n → Fin m) (hd : ∀ i, (d i).val = i.val)
    (r : ℕ) (x : Fin m) :
    Codes m (blankRowCode m n r x) (fun _ G v => ∀ y ∈ (v ∘ d) '' row r, ¬ G.Adj (v x) y) := by
  refine codes_onRow d r _ (fun _ G v y => ¬ G.Adj (v x) y) ?_
  intro i
  have h := (adj x (d i)).not
  rw [hd] at h
  exact h

def independentCode (m n r : ℕ) := onRowCode m n r (blankRowCode m n r)

theorem prim_independent {m n r : α → ℕ} (hm : Primrec m) (hn : Primrec n)
    (hr : Primrec r) : Primrec fun t => independentCode (m t) (n t) (r t) :=
  prim_onRow hm hn hr (prim_blankRow (hm.comp fst) (hn.comp fst) (hr.comp fst) snd).to₂

theorem codes_independent (d : Fin n → Fin m) (hd : ∀ i, (d i).val = i.val) (r : ℕ) :
    Codes m (independentCode m n r) (fun _ G v => Independent G ((v ∘ d) '' row r)) := by
  refine codes_onRow d r _ (fun _ G v x => ∀ y ∈ (v ∘ d) '' row r, ¬ G.Adj x y) ?_
  intro i
  have h := codes_blankRow d hd r (d i)
  rw [hd] at h
  exact h

/-- Testing membership by equality, rather than inspecting the second
mask at the same index, detects two names for a common neighbor. -/
def disjointCode (m n a b : ℕ) :=
  onRowCode m n a fun i => FormulaCode.not (rowCode m n b i)

theorem prim_disjoint {m n a b : α → ℕ} (hm : Primrec m) (hn : Primrec n)
    (ha : Primrec a) (hb : Primrec b) :
    Primrec fun t => disjointCode (m t) (n t) (a t) (b t) :=
  prim_onRow hm hn ha (primrec_not.comp
    (prim_row (hm.comp fst) (hn.comp fst) (hb.comp fst) snd)).to₂

theorem codes_disjoint (d : Fin n → Fin m) (hd : ∀ i, (d i).val = i.val) (a b : ℕ) :
    Codes m (disjointCode m n a b) (fun _ _ v =>
      Disjoint ((v ∘ d) '' row a) ((v ∘ d) '' row b)) := by
  refine (codes_onRow d a _ (fun _ _ v x => x ∉ (v ∘ d) '' row b) ?_).congr ?_
  · intro i
    have h := (codes_row d hd b (d i)).not
    rw [hd] at h
    exact h
  · exact fun _ _ _ => Set.disjoint_left.symm

/-- T3 with the center in slot n, before checking newly completed tests. -/
def readyCode (n a b : ℕ) :=
  let m := n+1
  FormulaCode.inf (centerCode m n) (FormulaCode.inf (closedTipsCode m n)
    (FormulaCode.inf (independentCode m n a) (FormulaCode.inf (independentCode m n b)
      (FormulaCode.inf (disjointCode m n a b)
        (FormulaCode.inf (blankRowCode m n a n) (blankRowCode m n b n))))))

theorem prim_ready {n a b : α → ℕ} (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun t => readyCode (n t) (a t) (b t) := by
  have m := Primrec.succ.comp hn
  exact primrec₂_inf.comp (primrec_centerCode.comp m hn)
    (primrec₂_inf.comp (prim_closedTips.comp m hn)
      (primrec₂_inf.comp (prim_independent m hn ha) (primrec₂_inf.comp (prim_independent m hn hb)
        (primrec₂_inf.comp (prim_disjoint m hn ha hb)
          (primrec₂_inf.comp (prim_blankRow m hn ha hn) (prim_blankRow m hn hb hn))))))

theorem codes_ready (n a b : ℕ) :
    Codes (n+1) (readyCode n a b) (fun _ G v =>
      let d := v ∘ Fin.castSucc
      Owner G (v (Fin.last n)) ∧ ClosedTips G (Set.range d) ∧
      Independent G (d '' row a) ∧ Independent G (d '' row b) ∧
      Disjoint (d '' row a) (d '' row b) ∧
      ∀ x ∈ d '' row a ∪ d '' row b, ¬ G.Adj (v (Fin.last n)) x) := by
  let d : Fin n → Fin (n+1) := Fin.castSucc
  have hd (i : Fin n) : (d i).val = i.val := rfl
  have blank := (codes_blankRow d hd a (Fin.last n)).inf (codes_blankRow d hd b (Fin.last n))
  exact (codes_center (Fin.last n)).inf ((codes_closedTips d hd).inf
    ((codes_independent d hd a).inf ((codes_independent d hd b).inf
      ((codes_disjoint d hd a b).inf (blank.congr (fun _ _ _ => Set.forall_mem_union.symm))))))

end VCSimpler.FO.TriangleGraph.EffectiveRequests
