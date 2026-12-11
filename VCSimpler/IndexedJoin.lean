module

public import VCSimpler.FreeSpan
public import VCSimpler.Limit
public import VCSimpler.Successor
public import TauCeti.SetTheory.Cardinal.AlephOne

/-! # Amalgamating indexed extension requests by appending fresh points -/

@[expose] public section

namespace VCSimpler.Chart

variable {a n : ℕ}

def donorInclusion (f : Fin a ↪ Fin n) (k : ℕ) : Fin (a+k) ↪ Fin (n+k) where
  toFun := Fin.append (Fin.castAdd k ∘ f) (Fin.natAdd n)
  inj' := Fin.append_injective_iff.mpr ⟨(Fin.castAddEmb k).injective.comp f.injective,
    (Fin.natAddEmb n).injective,fun i j h => by
      have eq := congrArg Fin.val h
      change (f i).val = n + j.val at eq
      omega⟩

theorem donor_left (f : Fin a ↪ Fin n) (k : ℕ) (i : Fin a) :
    donorInclusion f k (Fin.castAdd k i) = Fin.castAdd k (f i) := by simp [donorInclusion]

theorem donor_right (f : Fin a ↪ Fin n) (k : ℕ) (i : Fin k) :
    donorInclusion f k (Fin.natAdd a i) = Fin.natAdd n i := by simp [donorInclusion]

def indexedPlacement (f : Fin a ↪ Fin n) (k : ℕ) : Placement f (Fin.castAddEmb k) (Fin (n+k)) where
  left := Fin.castAddEmb k
  right := donorInclusion f k
  commute := by apply Function.Embedding.ext; intro i; exact (donor_left f k i).symm
  cover := by
    apply Finset.eq_univ_of_forall
    intro x
    induction x using Fin.addCases with
    | left i => exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ i))
    | right i => exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨Fin.natAdd a i,Finset.mem_univ _,donor_right ..⟩)
  meet := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).1
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).2
      induction j using Fin.addCases with
      | left j => exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,(donor_left ..).symm.trans hj⟩
      | right j =>
        have eq := congrArg Fin.val (hi.trans (hj.symm.trans (donor_right f k j)))
        change i.val = n + j.val at eq
        omega
    · intro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ (Finset.mem_univ (f i)),
        Finset.mem_map.mpr ⟨Fin.castAdd k i,Finset.mem_univ _,donor_left ..⟩⟩

theorem indexed_amalgamation {ξ : Ordinal.{0}} {k} {A : Chart (Fin a) ξ} {C : Chart (Fin n) ξ}
    {D : Chart (Fin (a+k)) ξ} {f : Fin a ↪ Fin n} (hc : A.Embeds C f)
    (hd : A.Embeds D (Fin.castAddEmb k)) :
    ∃ G : Chart (Fin (n+k)) ξ, C.Embeds G (Fin.castAddEmb k) ∧ D.Embeds G (donorInclusion f k) :=
  (indexedPlacement f k).amalgamate hc hd

open Ordinal in
theorem countable_at (ξ : Ordinal.{0}) (hξ : ξ < ω₁) (n : ℕ) : Countable (Chart (Fin n) ξ) := by
  classical
  have := (Cardinal.countable_Iio_of_lt_omega_one hξ).to_subtype
  let pack (C : Chart (Fin n) ξ) (i : Fin n) : Option (Set.Iio ξ × ℕ+) :=
    match he : C.label i with
    | none => none
    | some (β,d) => some (⟨β,(Stamp.project_eq_some.mp ((C.visible i).trans he)).1⟩,d)
  let unpack : Option (Set.Iio ξ × ℕ+) → Stamp := Option.map (fun (i,d) => (i.val,d))
  have dec (C : Chart (Fin n) ξ) (i : Fin n) : unpack (pack C i) = C.label i := by
    unfold pack unpack
    split <;> simp_all
  apply Function.Injective.countable (f := fun C : Chart (Fin n) ξ => (C.tables,pack C))
  intro C D eq
  apply Chart.ext_tables_label (congrArg Prod.fst eq)
  funext i
  exact (dec C i).symm.trans ((congrArg unpack (congrFun (congrArg Prod.snd eq) i)).trans (dec D i))

end VCSimpler.Chart
