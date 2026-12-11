module

public import VCSimpler.Strip
public import VCSimpler.DonorLift
public import Mathlib.Data.Nat.Pairing

/-! # Dovetailing finite chart extensions on initial segments of the naturals -/

@[expose] public section

namespace VCSimpler.Generic

open Chart Ordinal

structure Node (ξ : Ordinal.{0}) where
  size : ℕ
  chart : Chart (Fin size) ξ

variable {ξ : Ordinal.{0}}

structure Prefix (P Q : Node ξ) : Prop where
  le_size : P.size ≤ Q.size
  embeds : P.chart.Embeds Q.chart (Fin.castLEEmb le_size)

theorem Prefix.refl (P : Node ξ) : Prefix P P where
  le_size := le_rfl
  embeds := by
    have he : Fin.castLEEmb (le_refl P.size) = Function.Embedding.refl _ := by ext; rfl
    rw [he]; exact ⟨by simp,by simp,by simp,fun _ => rfl⟩

theorem Prefix.trans {P Q R : Node ξ} (h : Prefix P Q) (k : Prefix Q R) : Prefix P R :=
  ⟨h.le_size.trans k.le_size,h.embeds.comp k.embeds⟩

abbrev Request (ξ : Ordinal.{0}) := Σ a : ℕ, Chart (Fin (a+1)) ξ × (Fin a → ℕ)

namespace Request

variable (q : Request ξ) (P : Node ξ)

def Ready := ∃ A : Chart (Fin q.1) ξ, ∃ f : Fin q.1 ↪ Fin P.size,
  A.Embeds P.chart f ∧ A.Embeds q.2.1 (Fin.castAddEmb 1) ∧ ∀ i, (f i).val = q.2.2 i

def Realized := ∃ f : Fin (q.1 + 1) ↪ Fin P.size,
  q.2.1.Embeds P.chart f ∧ ∀ i, (f (Fin.castAdd 1 i)).val = q.2.2 i

theorem Ready.mono {q : Request ξ} {P Q : Node ξ} (h : Ready q P) (k : Prefix P Q) : Ready q Q := by
  obtain ⟨A,f,hA,hD,eq⟩ := h
  exact ⟨A,f.trans _,hA.comp k.embeds,hD,eq⟩

theorem Realized.mono {q : Request ξ} {P Q : Node ξ} (h : Realized q P) (k : Prefix P Q) : Realized q Q := by
  obtain ⟨f,hf,eq⟩ := h
  exact ⟨f.trans _,hf.comp k.embeds,eq⟩

theorem extend (h : Ready q P) : ∃ Q, Prefix P Q ∧ Realized q Q := by
  obtain ⟨A,f,hA,hD,eq⟩ := h
  obtain ⟨G,s⟩ := strip hA hD True
  exact ⟨⟨_,G⟩,⟨Nat.le_add_right ..,s.left⟩,donorInclusion f _,s.right,fun i => by rw [donor_left]; exact eq i⟩

end Request

noncomputable def uniform (ξ : Ordinal.{0}) (n : ℕ) [Subsingleton (Fin n)] : Chart (Fin n) ξ :=
  (Chart.allTop (⟨Uniform.tables _ 1,Uniform.legal _⟩ : BaseChart n)).promote bot_le

theorem empty_embeds {n : ℕ} (C : Chart (Fin n) ξ) (f : Fin 0 ↪ Fin n) : (uniform ξ 0).Embeds C f := by
  have h := Uniform.empty_fits C.base f
  refine ⟨fun S => ?_, fun S T => ?_,fun _ i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  · rw [Finset.map_eq_image]; exact h.2.1 S
  · rw [Finset.map_eq_image,Finset.map_eq_image]; exact h.2.2.1 S T

theorem grow (P : Node ξ) : ∃ Q : Node ξ, Prefix P Q ∧ P.size < Q.size := by
  let f : Fin 0 ↪ Fin P.size := ⟨Fin.elim0,Function.injective_of_subsingleton _⟩
  let : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨G,s⟩ := strip (empty_embeds P.chart f)
    (empty_embeds (uniform ξ (0+1)) (Fin.castAddEmb 1)) True
  exact ⟨⟨_,G⟩,⟨Nat.le_succ _,s.left⟩,Nat.lt_succ_self _⟩

theorem step (P : Node ξ) (q : Request ξ) :
    ∃ Q, Prefix P Q ∧ P.size < Q.size ∧ (q.Ready P → q.Realized Q) := by
  by_cases ready : q.Ready P
  · obtain ⟨Q,h,got⟩ := q.extend P ready
    obtain ⟨R,k,g⟩ := grow Q
    exact ⟨R,h.trans k,h.le_size.trans_lt g,fun _ => got.mono k⟩
  · obtain ⟨Q,h,g⟩ := grow P
    exact ⟨Q,h,g,fun hr => (ready hr).elim⟩

structure Chain (ξ : Ordinal.{0}) where
  node : ℕ → Node ξ
  inclusion (i j) : i ≤ j → Prefix (node i) (node j)
  grows (i) : i ≤ (node i).size
  receives (i) (q : Request ξ) : q.Ready (node i) → ∃ j, q.Realized (node j)

theorem nonempty_chain (ξ : Ordinal.{0}) (hξ : ξ < ω₁) : Nonempty (Chain ξ) := by
  classical
  have ct (n) := Chart.countable_at ξ hξ n
  let en := Encodable.ofCountable (Request ξ)
  let : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  let nil : Request ξ := ⟨0,uniform ξ (0+1),Fin.elim0⟩
  let req (n : ℕ) := (en.decode n.unpair.1).getD nil
  let P (n : ℕ) : Node ξ := Nat.rec ⟨0,uniform ξ 0⟩ (fun i prev => (step prev (req i)).choose) n
  have next (i : ℕ) := (step (P i) (req i)).choose_spec
  have inclusion (i j : ℕ) (le : i ≤ j) : Prefix (P i) (P j) := by
    induction j, le using Nat.le_induction with
    | base => exact Prefix.refl _
    | succ j _ ih => exact ih.trans (next j).1
  refine ⟨⟨P,inclusion,?_,?_⟩⟩
  · intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (next i).2.1)
  · intro i q ready
    let j := Nat.pair (en.encode q) i
    have eq : req j = q := by simp [req,j,en.encodek]
    have hr := ready.mono (inclusion i j (Nat.right_le_pair ..))
    exact ⟨j+1,eq ▸ (next j).2.2 (eq ▸ hr)⟩

end VCSimpler.Generic
