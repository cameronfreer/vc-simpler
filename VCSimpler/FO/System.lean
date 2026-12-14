module

public import VCSimpler.FO.Budget
public import VCSimpler.FO.Admission

/-! # Every infinite system of the admitted blocks receives at zero -/

@[expose] public section

namespace VCSimpler.FO.Intrinsic

open Chart

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {n k : ℕ} {X : Type} [DecidableEq X]

theorem admitted_empty (b : Block 0 0) : Admitted 0 b := by
  rw [Admitted]
  exact ⟨fun _ lt => (Nat.not_lt_zero _ lt).elim,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩

theorem admitted_singleton (b : Block 1 0) : Admitted 1 b := by
  rw [Admitted]
  constructor
  · intro n lt d _ _
    have : n = 0 := by omega
    subst n
    exact admitted_empty d
  · intro j lt o
    have := o.small
    omega

/-- A named copy is an enumeration of an actual block. Coherence is
stated only for nested copies. The proof needs no point enumeration of X. -/
structure System (X : Type) [DecidableEq X] where
  names : ∀ {n}, Block n 0 → (Fin n ↪ X) → Prop
  cover (S : Finset X) : ∃ n, ∃ (b : Block n 0) (f : Fin n ↪ X), names b f ∧ S ⊆ carrier f
  admitted {n : ℕ} {b : Block n 0} {f} : names b f → Admitted n b
  nested {n m : ℕ} {b : Block n 0} {c : Block m 0} {f g} : names b f → names c g →
    carrier f ⊆ carrier g → ∃ i, b.Embeds c i ∧ i.trans g = f
  restrict {n m : ℕ} {b : Block n 0} {c : Block m 0} {i g} :
    names c g → b.Embeds c i → names b (i.trans g)

theorem System.receives [Infinite X] (M : System X)
    {a : Block n 0} {b : Block (n+k) 0} {f : Fin n ↪ X}
    (root : M.names a f) (ok : Admitted _ b)
    (fits : a.Embeds b (Fin.castAddEmb k)) (minimal : b.Fixed (Fin.castAddEmb k)) :
    ∃ g, M.names b g ∧ (Fin.castAddEmb k).trans g = f := by
  by_cases no : k = 0
  · subst k
    have e : a.Embeds b (Equiv.refl (Fin n)).toEmbedding := fits
    exact ⟨_,M.restrict root (e.inverse _),rfl⟩
  let cost := max (n+k) (Finset.univ.sup fun S => Finset.univ.sup (b.tables.row S))
  let isBlock (S : Finset X) :=
    ∃ m, ∃ (c : Block m 0) (g : Fin m ↪ X), M.names c g ∧ carrier g = S
  have cover (S) : ∃ E, isBlock E ∧ S ⊆ E := by
    obtain ⟨m,c,g,h,sub⟩ := M.cover S
    exact ⟨_,⟨_,_,_,h,rfl⟩,sub⟩
  suffices test : ∀ E F, isBlock E → isBlock F → carrier f ⊆ E → E ⊂ F → cost < E.card →
      ∃ g, M.names b g ∧ (Fin.castAddEmb k).trans g = f by
    obtain ⟨_,_,h⟩ := automatic isBlock cover (carrier f) cost (fun _ =>
      ∃ g, M.names b g ∧ (Fin.castAddEmb k).trans g = f) test
    exact h
  rintro E F ⟨j,e,h,he,rfl⟩ ⟨m,c,g,hc,rfl⟩ sub lt large
  have jm := Finset.card_lt_card lt
  simp only [carrier,Finset.card_map,Finset.card_univ,Fintype.card_fin] at jm large
  let o : Offer j := ⟨n,k,a,b,fits,minimal,Nat.pos_of_ne_zero no,
    lt_of_le_of_lt (le_max_left ..) large⟩
  have price : Affordable o := by
    intro S x
    apply lt_of_le_of_lt _ large
    exact le_trans (Finset.le_sup (f := b.tables.row S) (Finset.mem_univ x))
      (le_trans (Finset.le_sup (f := fun S => Finset.univ.sup (b.tables.row S)) (Finset.mem_univ S))
        (le_max_right ..))
  obtain ⟨i,ai,rfl⟩ := M.nested root he sub
  obtain ⟨u,eu,rfl⟩ := M.nested he hc lt.1
  have adm := M.admitted hc
  rw [Admitted] at adm
  have hit : Occurs o c (i.trans u) := by
    by_contra fail
    apply adm.2 j jm o price ok (i.trans u)
    have eq : zero c = c := Chart.ext_tables_label rfl (funext c.visible)
    refine ⟨⟨carrier u,(eu.closed _).mp e.tables.univ_closed,?_,by simp [carrier],?_⟩,?_,fail⟩
    · intro all
      have := congrArg Finset.card all
      simp [carrier] at this
      omega
    · unfold carrier
      rw [← Finset.map_map]
      exact Finset.map_subset_map.mpr (Finset.subset_univ _)
    · rw [eq]
      exact ai.comp eu
  obtain ⟨w,hw,eq⟩ := hit
  have idc : zero c = c := Chart.ext_tables_label rfl (funext c.visible)
  rw [idc] at hw
  exact ⟨_,M.restrict hc hw,congrArg (fun v => v.trans g) eq⟩

end VCSimpler.FO.Intrinsic
