module

public import VCSimpler.FO.AuxiliaryDecidableBounds

/-! # Recognizing the order, node, mark and weight clauses -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti EffectiveSearch

namespace Recognition

/-- Follow the leftmost branch of a formula. In these clauses its first
atom already witnesses a bound on the level parameter. -/
private def firstLevel : ∀ {n}, Form n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel r _ => r.val.1
  | _, .imp φ _ => firstLevel φ
  | _, .all φ => firstLevel φ

private theorem firstLevel_le {n : ℕ} (φ : Form n) :
    firstLevel φ ≤ weight φ.code := by
  induction φ with
  | falsum | equal => exact Nat.zero_le _
  | rel r v => exact level_le_rel r v
  | imp φ ψ ih _ =>
    rw [firstLevel,BoundedFormula.code_imp,weight_imp]
    omega
  | all φ ih =>
    rw [firstLevel,BoundedFormula.code_all,weight_all]
    omega

private theorem firstLevel_alls {k : ℕ} (φ : Form k) :
    firstLevel φ.alls = firstLevel φ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [BoundedFormula.alls,ih,firstLevel]

private theorem firstLevel_ex {k : ℕ} (φ : Form (k+1)) :
    firstLevel φ.ex = firstLevel φ := rfl

private theorem firstLevel_inf {k : ℕ} (φ ψ : Form k) :
    firstLevel (φ ⊓ ψ) = firstLevel φ := rfl

private theorem firstLevel_unary {k : ℕ} (r : lang.Relations 1) (i : Fin k) :
    firstLevel (OrderClause.unary r i) = r.val.1 := rfl

private theorem firstLevel_parent {k : ℕ} (n : ℕ) (i j : Fin k) :
    firstLevel (NodeClause.parent n i j) = n+2 := rfl

private theorem firstLevel_sim {k : ℕ} (n : ℕ) (i j l : Fin k) :
    firstLevel (NodeClause.sim n i j l) = n+1 := by cases n <;> rfl

private theorem node_level (n : ℕ) : (SortTag.nodes n).symbol.val.1 = n+1 := by
  cases n <;> rfl

private theorem vertex_level (n : ℕ) : (SortTag.vertices n).symbol.val.1 = n+1 := by
  cases n <;> rfl

private theorem mark_level (n : ℕ) : (markSymbol n).val.1 = n+1 := by
  cases n <;> rfl

local macro "first_level" : tactic => `(tactic|
  (apply le_trans _ (firstLevel_le _)
   simp only [firstLevel_alls,firstLevel_ex,firstLevel_inf,firstLevel_unary,
     firstLevel_parent,firstLevel_sim,firstLevel,NodeClause.node,
     node_level,vertex_level,mark_level,threshold_level]
   omega))

theorem primrec_nodeTheory : PrimrecPred (axiomCodes nodeTheory) := by
  apply of_batch nodeFamily
  intro n x hx
  change x ∈ (nodeBatch n).map (fun c => c.sentence.code) at hx
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp hx
  simp only [nodeBatch,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [NodeClause.sentence,NodeClause.body] <;> first_level

theorem primrec_markTheory : PrimrecPred (axiomCodes markTheory) := by
  apply of_batch markFamily
  intro n x hx
  change x ∈ (markBatch n).map (fun c => c.sentence.code) at hx
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp hx
  simp only [markBatch,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> rw [MarkClause.sentence] <;> first_level

theorem primrec_weightTheory : PrimrecPred (axiomCodes weightTheory) := by
  apply of_batch weightFamily
  intro n x hx
  change x ∈ [(WeightClause.sentence n).code] at hx
  rw [List.mem_singleton.mp hx,WeightClause.sentence,WeightClause.matrix]
  first_level

private theorem sort_le (s : SortTag) {k : ℕ} (i : Fin k) :
    sortIndex s ≤ 2 * weight (OrderClause.unary s.symbol i).code := by
  have le : s.symbol.val.1 ≤ weight (OrderClause.unary s.symbol i).code :=
    level_le_rel s.symbol ![slot i]
  cases s with
  | order => exact Nat.zero_le _
  | nodes n => rw [node_level] at le; rw [sortIndex]; omega
  | vertices n => rw [vertex_level] at le; rw [sortIndex]; omega

/-- The order enumeration has two independent sort indices. The fixed clauses
occur in batch (0,0) and the threshold clauses use only the first index. -/
private theorem order_bound (c : OrderClause) :
    ∃ i ≤ 2 * weight c.sentence.code, ∃ j ≤ 2 * weight c.sentence.code,
      c ∈ orderBatch (i,j) := by
  cases c with
  | separate s t ne =>
    have neq : sortIndex s ≠ sortIndex t := fun e =>
      ne (by rw [← sortAt_sortIndex s,← sortAt_sortIndex t,e])
    refine ⟨sortIndex s,?_,sortIndex t,?_,by simp [orderBatch,separation,neq,sortAt_sortIndex]⟩
    all_goals
      simp only [OrderClause.sentence,BoundedFormula.code_all,BoundedFormula.code_imp,
        BoundedFormula.code_not,weight_all,weight_imp]
      have hn := weight_not (OrderClause.unary (k := 1) t.symbol 0).code
      have hs := sort_le s (k := 1) 0
      have ht := sort_le t (k := 1) 0
      omega
  | typed | irrefl | trans | linear | dense | noMin | noMax =>
    exact ⟨0,Nat.zero_le _,0,Nat.zero_le _,by simp [orderBatch]⟩
  | thresholdMem i | existsValue i | uniqueValue i | increasing i =>
    refine ⟨i,?_,0,Nat.zero_le _,by simp [orderBatch]⟩
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    rw [OrderClause.sentence]
    first_level

theorem primrec_orderTheory : PrimrecPred (axiomCodes orderTheory) := by
  have hb : Primrec fun x => 2 * weight x := nat_mul.comp (const 2) primrec_weight
  have scan : PrimrecPred fun x => ∃ i ≤ 2 * weight x, ∃ j ≤ 2 * weight x,
      x ∈ (orderBatch (i,j)).map fun c => c.sentence.code := by
    apply exists_le hb
    apply exists_le (hb.comp snd)
    exact mem_codes (primrec_orderBatch.comp ((fst.comp snd).pair fst)) (snd.comp snd)
  apply scan.of_eq
  intro x
  constructor
  · rintro ⟨_,_,_,_,h⟩
    obtain ⟨c,_,e⟩ := List.mem_map.mp h
    exact ⟨_,⟨c,rfl⟩,e⟩
  · rintro ⟨_,⟨c,rfl⟩,rfl⟩
    obtain ⟨i,hi,j,hj,h⟩ := order_bound c
    exact ⟨i,hi,j,hj,List.mem_map.mpr ⟨c,h,rfl⟩⟩

end Recognition

end VCSimpler.FO.Auxiliary.EffectiveDiagram
