module

public import VCSimpler.OrdinalTower

/-! # Prescribing the first finite chart of a history -/

@[expose] public section

namespace VCSimpler.UncountableModel.Tower

open Chart Set Ordinal

variable {w : Height} {K : ℕ∞} {X : Type} (e : Index ≃ X)

abbrev Rule (w : Height) (X : Type) (K : ℕ∞) :=
  Index → Set (Node w X K) → Set (Node w X K) → Prop

def Feasible (e : Index ≃ X) (P : Rule w X K) :=
  ∀ i S, Good S → (∀ B ∈ S, e i ∉ range B.pt) → ∃ T, Step (e i) S T ∧ P i S T

def slot (n : ℕ) : Index :=
  ⟨n,(natCast_lt_omega0 n).trans omega0_lt_omega_one⟩

theorem slot_lt {n : ℕ} {i : Index} : i < slot (n+1) ↔ i ≤ slot n := by
  change i.val < (↑(n+1) : Ordinal) ↔ i.val ≤ (n : Ordinal)
  rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one, Order.lt_succ_iff]

theorem start_point (F : Chart (Fin 1) w.ξ) (ok : F.topGrade ≤ K)
    {S : Set (Node w X K)} {x : X} (g : Good S) (fresh : ∀ B ∈ S, x ∉ range B.pt) :
    ∃ T, Step x S T := by
  let a : (Node.empty w X K).Extra x :=
    ⟨F, Generic.empty_embeds _ _,ok,fresh _ g.nil⟩
  obtain ⟨T,h,_⟩ := add g fresh g.nil a
  exact ⟨T,h⟩

/-- A finite prefix can prescribe an arbitrary chart, up to enumeration.
The rule at a step uses only the preceding family and the next point. -/
theorem start (F : Chart (Fin 1) w.ξ) (ok : F.topGrade ≤ K)
    {n} (D : Chart (Fin n) w.ξ) (bound : D.topGrade ≤ K) :
    ∃ (A : Node w X K) (p : Fin A.n ≃ Fin n) (P : Rule w X K),
      A.c.Embeds D p.toEmbedding ∧
      (∀ x, x ∈ range A.pt ↔ e.symm x < slot n) ∧ Feasible e P ∧
      ∀ H : History w e K,
        (∀ i < slot n, P i (prior i (fun j _ => H.stage j)) (H.stage i)) →
        A ∈ prior (slot n) (fun j _ => H.stage j) := by
  classical
  induction n with
  | zero =>
    refine ⟨Node.empty w X K, Equiv.refl _, fun _ _ _ => True,
      Generic.empty_embeds D _,?_,?_,fun _ _ => mem_insert ..⟩
    · intro x
      constructor
      · rintro ⟨i,_⟩
        exact Fin.elim0 i
      · intro lt
        change (e.symm x).val < ((0 : ℕ) : Ordinal) at lt
        simp at lt
    · intro i S g fresh
      obtain ⟨T,h⟩ := start_point F ok g fresh
      exact ⟨T,h,trivial⟩
  | succ n ih =>
    obtain ⟨B,_,t,_,_,emb⟩ := (Generic.empty_embeds D (emptyMap _)).factor (by omega)
    obtain ⟨A,p,P,ab,pts,feas,forced⟩ := ih B
      (le_trans (ENat.natCast_le_natCast.mpr
        (by simpa only [atGrade_self] using emb.atGrade_le w.ξ)) bound)
    obtain ⟨k,q,eq⟩ := enumerate_node (p.toEmbedding.trans t)
    have sz : k = 1 := by
      have a := Fintype.card_congr p
      have b := Fintype.card_congr q
      simp only [Fintype.card_fin] at a b
      omega
    subst k
    let G := D.reindex q
    have toG : A.c.Embeds G (Fin.castAddEmb 1) := by
      have m := (ab.comp emb).comp (Embeds.inverse q (D.reindex_embeds q))
      rwa [show (p.toEmbedding.trans t).trans q.symm.toEmbedding = Fin.castAddEmb 1 from
        Function.Embedding.ext fun i => q.symm_apply_eq.mpr (eq i).symm] at m
    let E : A.Extra (e (slot n)) :=
      ⟨G,toG,le_trans (ENat.natCast_le_natCast.mpr
        (by simpa only [atGrade_self] using (D.reindex_embeds q).atGrade_le w.ξ)) bound,fun h => (lt_irrefl (slot n)) (by simpa using (pts _).mp h)⟩
    let Q : Rule w X K := fun i S T =>
      if i = slot n then (A ∈ S → E.node ∈ T) else P i S T
    refine ⟨E.node,q,Q,D.reindex_embeds q,?_,?_,?_⟩
    · intro x
      rw [slot_lt]
      constructor
      · intro h
        rcases E.old_or_last h with old | rfl
        · exact ((pts _).mp old).le
        · simp
      · intro h
        rcases h.eq_or_lt with eq | lt
        · rw [e.symm_apply_eq.mp eq]
          exact E.last
        exact Node.range_le E.contains ((pts _).mpr lt)
    · intro i S g fresh
      by_cases hi : i = slot n
      · subst i
        simp only [Q, ite_true]
        by_cases ha : A ∈ S
        · obtain ⟨T,h,b⟩ := add g fresh ha E
          exact ⟨T,h,fun _ => b⟩
        obtain ⟨T,h⟩ := start_point F ok g fresh
        exact ⟨T,h,fun z => (ha z).elim⟩
      simpa [Q, hi] using feas i S g fresh
    · intro H h
      have ha := forced H (fun i lt => by
        simpa [Q, lt.ne] using h i (slot_lt.mpr lt.le))
      have r := h (slot n) (slot_lt.mpr le_rfl)
      simp only [Q, ite_true] at r
      exact .inr (mem_iUnion.mpr ⟨⟨_,slot_lt.mpr le_rfl⟩,r ha⟩)

end VCSimpler.UncountableModel.Tower
