module

public import VCSimpler.ListDescent
public import VCSimpler.OneDiagram

/-! # A test on the first directed order without a comparison on the second

C consists of first marks. An entry of test c x is a positive diagram
over c and the candidate x. It rejects x if that diagram cannot occur
on the two marked domains. -/

@[expose] public section

namespace VCSimpler.Cuts

open Set ListDescent

variable {C X D L : Type*} (test : C → X → Set D) (q : X → Prop)

def rejects (c : C) (x : X) :=
  ∃ d ∈ test c x, ∀ a y, d ∈ test a y → ¬q y

theorem reject_sound {c : C} {x : X} (h : rejects test q c x) : ¬q x := by
  obtain ⟨d,h,k⟩ := h
  exact k c x h

/-- Adding a witness for the first comparison to a diagram transfers
its incompatibility with the second mark. -/
theorem reject_mono [Preorder C]
    (pack : ∀ c a : C, c ≤ a → ∀ x, ∀ d ∈ test c x, ∃ e ∈ test a x,
      ∀ b y, e ∈ test b y → ∃ u, d ∈ test u y)
    {c a : C} (le : c ≤ a) {x : X} (h : rejects test q c x) :
    rejects test q a x := by
  obtain ⟨d,hd,no⟩ := h
  obtain ⟨e,he,f⟩ := pack _ _ le _ _ hd
  refine ⟨e,he,?_⟩
  intro b y h
  obtain ⟨u,w⟩ := f b y h
  exact no u y w

/-- Any extra demand of a candidate which survives all tests must be
approximated from below inside the specified second list. -/
theorem reject_or_approx (rows : X → Set (Set L)) (goal : Set (Set L))
    (real : ∀ y, q y → rows y = goal) {x : X} {r : Set L}
    (extra : r ∉ goal)
    (bound : ∀ F : Set L, F.Finite → F ⊆ r →
      ∃ c, ∃ d ∈ test c x, ∀ b y, d ∈ test b y → ∃ s ∈ rows y, F ⊆ s ∧ s ⊆ r) :
    (∃ c, rejects test q c x) ∨ Approximated goal r := by
  by_cases h : ∃ c, rejects test q c x
  · exact .inl h
  right
  intro F fin sub
  obtain ⟨c,d,p,u⟩ := bound F fin sub
  by_contra none
  apply h
  refine ⟨c,d,p,?_⟩
  intro b y hy hyq
  obtain ⟨s,hs,lo,hi⟩ := u b y hy
  rw [real y hyq] at hs
  exact none ⟨s,hs,⟨hi,fun back => extra ((Set.Subset.antisymm hi back) ▸ hs)⟩,lo⟩

variable {T S : Type*} [Preorder C]
  (up : ∀ x y : C, ∃ z, x ≤ z ∧ y ≤ z)
  (K : C → X → Prop) (mono : ∀ a b, a ≤ b → ∀ x, K a x → K b x)
  (w : S → X → Prop) (eventual : ∀ s y, w s y → ∃ c, K c y)

include up mono eventual

/-- Even if the witnessing diagrams vary, rejection itself realizes the
strict order matrix. The first index may dominate a prescribed enumeration. -/
theorem rejection_matrix
    (esc : ∀ c, ∃ s y, w s y ∧ ¬K c y) (v : ℕ → C) :
    ∃ (c : ℕ → C) (y : ℕ → X), StrictMono c ∧ (∀ i, v i ≤ c i) ∧
      (∀ i, ∃ s, w s (y i)) ∧ (∀ i j, K (c i) (y j) ↔ j < i) := by
  let hit (y : X) (c : C) := (∃ s, w s y) ∧ ¬K c y
  have many (c : C) : ∃ y d, c ≤ d ∧ hit y d := by
    obtain ⟨s,y,a,b⟩ := esc c
    exact ⟨y,c,le_rfl,⟨s,a⟩,b⟩
  have stop (y : X) : ∃ c, ∀ d, c ≤ d → ¬hit y d := by
    by_cases h : ∃ s, w s y
    · obtain ⟨s,hs⟩ := h
      obtain ⟨c,k⟩ := eventual s y hs
      exact ⟨c,fun d le p => p.2 (mono c d le y k)⟩
    exact ⟨v 0,fun _ _ p => h p.1⟩
  obtain ⟨y,c,cm,cv,diag,m⟩ := raw_half_graph up hit many stop v
  refine ⟨c,y,cm,cv,fun i => (diag i).1,?_⟩
  intro i j
  constructor
  · exact fun k => lt_of_not_ge (fun le => (diag j).2 (mono _ _ (cm.monotone le) _ k))
  · intro lt
    by_contra no
    exact lt.not_ge ((m j i).mp ⟨c i,le_rfl,(diag j).1,no⟩)

/-- Either a single diagram supplies the whole matrix, or the same
phenomenon occurs in the matching profiles of the other structure. -/
theorem rejection_or_profiles
    (sees : T → C → Prop) (extra : ℕ → T → Prop)
    (matchAll : ∀ n (cs : List C), ∃ t, extra n t ∧ ∀ c ∈ cs, sees t c)
    (lift : ∀ t, ∃ s, ∀ c, sees t c → ∃ y, w s y ∧ ¬K c y) (v : ℕ → C) :
    (∃ (s : S) (c : ℕ → C) (y : ℕ → X), StrictMono c ∧ (∀ i, v i ≤ c i) ∧
      (∀ i, w s (y i)) ∧ (∀ i j, K (c i) (y j) ↔ j < i)) ∨
    (∃ (t : ℕ → T) (c : ℕ → C), StrictMono c ∧ (∀ i, v i ≤ c i) ∧
      (∀ i, extra i (t i)) ∧ (∀ i j, sees (t i) (c j) ↔ j ≤ i)) := by
  by_cases h : ∃ s, ∀ c, ∃ y, w s y ∧ ¬K c y
  · obtain ⟨s,cof⟩ := h
    have e (c : C) : ∃ _ : Unit, ∃ y, w s y ∧ ¬K c y := ⟨(),cof c⟩
    obtain ⟨c,y,cm,cv,diag,m⟩ :=
      rejection_matrix up K mono (fun _ : Unit => w s) (fun _ => eventual s) e v
    exact .inl ⟨s,c,y,cm,cv,fun i => (diag i).choose_spec,m⟩
  right
  refine profile_half_graph up sees extra matchAll ?_ v
  intro t
  obtain ⟨s,e⟩ := lift t
  obtain ⟨c,hc⟩ := not_forall.mp (fun a => h ⟨s,a⟩)
  refine ⟨c,fun b le hb => ?_⟩
  obtain ⟨y,p,r⟩ := e b hb
  exact hc ⟨y,p,fun k => r (mono _ _ le _ k)⟩

end VCSimpler.Cuts
