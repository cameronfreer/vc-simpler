module

public import VCSimpler.FO.AuxiliaryRadoWeights
public import VCSimpler.FO.AuxiliaryRunIso

/-! # Finite histories of level-one edges along the marked path -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {p : ℕ → M} {x : M} {i j : ℕ} {A B : Finset M}

/-- An actual level-one edge has made `i` successful transfers and has
support `A` at mathematical level `i+1`. -/
inductive Reaches (p : ℕ → M) (x : M) : ℕ → Finset M → Prop
  | start (hx : Rado.E x) : Reaches p x 0 {x}
  | step {i : ℕ} {A B : Finset M} (prev : Reaches p x i A)
      (move : Moves (i+1) (p (i+1)) A B) : Reaches p x (i+1) B

/-- Lifetime counts successful transfers. Lifetime zero means the first
transfer is undefined. A nonedge has no lifetime. -/
def DiesAt (p : ℕ → M) (x : M) (i : ℕ) : Prop :=
  ∃ A, Reaches p x i A ∧ ∀ B, ¬ Moves (i+1) (p (i+1)) A B

theorem Reaches.edge (h : Reaches p x i A) : Rado.E x := by
  induction h with
  | start hx => exact hx
  | step _ _ ih => exact ih

theorem DiesAt.edge (h : DiesAt p x i) : Rado.E x := by
  obtain ⟨_,r,_⟩ := h
  exact r.edge

theorem Reaches.zero (h : Reaches p x 0 A) : A = {x} := by
  cases h
  rfl

theorem Reaches.pred (h : Reaches p x (i+1) B) :
    ∃ A, Reaches p x i A ∧ Moves (i+1) (p (i+1)) A B := by
  cases h with
  | step r m => exact ⟨_,r,m⟩

theorem Reaches.history (h : Reaches p x i A) :
    ∃ a : ℕ → Finset M, a 0 = {x} ∧
      (∀ j < i, Moves (j+1) (p (j+1)) (a j) (a (j+1))) ∧ a i = A := by
  induction h with
  | start _ => exact ⟨fun _ => {x},rfl,fun j hj => (Nat.not_lt_zero j hj).elim,rfl⟩
  | @step i A B _ m ih =>
    obtain ⟨a,h0,ha,rfl⟩ := ih
    refine ⟨Function.update a (i+1) B,by simp [h0],?_,by simp⟩
    intro j hj
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | lt
    · simpa using m
    · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact ha j lt

theorem Reaches.of_history (hx : Rado.E x) {a : ℕ → Finset M} (h0 : a 0 = {x})
    (ha : ∀ j < i, Moves (j+1) (p (j+1)) (a j) (a (j+1))) :
    Reaches p x i (a i) := by
  induction i with
  | zero => rw [h0]; exact .start hx
  | succ i ih =>
    exact (ih fun j hj => ha j (by omega)).step (ha i (by omega))

theorem Reaches.earlier (h : Reaches p x j B) (le : i ≤ j) :
    ∃ A, Reaches p x i A := by
  obtain ⟨a,h0,ha,_⟩ := h.history
  exact ⟨_,.of_history h.edge h0 (fun k hk => ha k (lt_of_lt_of_le hk le))⟩

variable (L : Laws M)

include L in
theorem Reaches.unique (h : Reaches p x i A) (k : Reaches p x i B) : A = B := by
  induction h generalizing B with
  | start _ => exact k.zero.symm
  | step _ m ih =>
    obtain ⟨_,r,t⟩ := k.pred
    exact Moves.unique L m ((ih r).symm ▸ t)

include L in
theorem DiesAt.last (h : DiesAt p x i) (r : Reaches p x j B) : j ≤ i := by
  by_contra! lt
  obtain ⟨A,a,stop⟩ := h
  obtain ⟨C,c⟩ := r.earlier lt
  obtain ⟨D,d,m⟩ := c.pred
  exact stop C (a.unique L d ▸ m)

include L in
theorem DiesAt.unique (h : DiesAt p x i) (k : DiesAt p x j) : i = j := by
  exact le_antisymm (k.last L h.choose_spec.1) (h.last L k.choose_spec.1)

include L in
theorem diesAt_iff (p : ℕ → M) (x : M) (i : ℕ) :
    DiesAt p x i ↔ (∃ A, Reaches p x i A) ∧ ¬ ∃ B, Reaches p x (i+1) B := by
  constructor
  · intro h
    exact ⟨⟨_,h.choose_spec.1⟩,fun ⟨_,s⟩ => (Nat.not_succ_le_self i) (h.last L s)⟩
  · rintro ⟨⟨A,r⟩,stop⟩
    exact ⟨A,r,fun B m => stop ⟨B,r.step m⟩⟩

end VCSimpler.FO.Auxiliary.Survival
