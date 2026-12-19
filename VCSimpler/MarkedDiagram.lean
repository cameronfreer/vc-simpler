module

public import VCSimpler.ListDescent

/-! # One marked diagram for an arbitrary finite number of levels

An edge R i s x y adjoins the ith mark and auxiliary witnesses to x.
The shape s records projection coordinates. A realization of the same
word uses the same shapes in the same order. -/

@[expose] public section

namespace VCSimpler.Packing

open ListDescent Set

variable {X S L : Type*} (R : ℕ → S → X → X → Prop) (b : ℕ → X → Set L)

def Chain : ℕ → List S → X → X → Prop
  | 0, ss, x, z => ss = [] ∧ x = z
  | i+1, ss, x, z => ∃ s ts y, ss = s :: ts ∧ R i s x y ∧ Chain i ts y z

def Certified (i : ℕ) (x : X) :=
  ∃ ss z, Chain R i ss x z ∧
    ∀ x' z', Chain R i ss x' z' → b 0 z' = b 0 z → b i x' = b i x

/-- One-step upper control, with any prescribed finite positive demands. -/
def Bounds :=
  ∀ i x F, Set.Finite F → F ⊆ b (i+1) x → ∃ s y, R i s x y ∧
    ∀ x' y', R i s x' y' → b i y' = b i y →
      F ⊆ b (i+1) x' ∧ b (i+1) x' ⊆ b (i+1) x

/-- A failure is localized on an actual partial chain above the original tuple. -/
inductive Obstruction : ℕ → X → Prop
  | here (i x) (h : Approximated (range (b (i+1))) (b (i+1) x)) : Obstruction (i+1) x
  | next (i x s y) (step : R i s x y) (lower : Obstruction i y) : Obstruction (i+1) x

theorem pack_or_approximate (bound : Bounds R b) (i : ℕ) (x : X) :
    Certified R b i x ∨ Obstruction R b i x := by
  induction i generalizing x with
  | zero =>
    refine .inl ⟨[],x,⟨rfl,rfl⟩,?_⟩
    rintro a z ⟨_,rfl⟩ h
    exact h
  | succ i ih =>
    by_cases force : ∃ s y, R i s x y ∧
        ∀ a z, R i s a z → b i z = b i y → b (i+1) a = b (i+1) x
    · obtain ⟨s,y,edge,exactly⟩ := force
      rcases ih y with ⟨ss,z,c,unique⟩ | bad
      · refine .inl ⟨s :: ss,z,⟨s,ss,y,rfl,edge,c⟩,?_⟩
        rintro a w ⟨t,ts,u,eq,e,ch⟩ h
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact exactly _ _ e (unique _ _ ch h)
      · exact .inr (.next i x s y edge bad)
    right
    apply Obstruction.here
    intro F fin sub
    obtain ⟨s,y,e,bracket⟩ := bound i x F fin sub
    by_contra no
    apply force
    refine ⟨s,y,e,?_⟩
    intro a z edge eq
    obtain ⟨lo,hi⟩ := bracket a z edge eq
    apply Subset.antisymm hi
    by_contra ne
    exact no ⟨_,mem_range_self a,⟨hi,ne⟩,lo⟩

theorem certificate (bound : Bounds R b)
    (isol : ∀ i x, ¬ Approximated (range (b (i+1))) (b (i+1) x)) (i : ℕ) (x : X) :
    Certified R b i x := by
  apply (pack_or_approximate R b bound i x).resolve_right
  intro h
  induction h with
  | here i x h => exact isol i x h
  | next _ _ _ _ _ _ ih => exact ih

end VCSimpler.Packing
