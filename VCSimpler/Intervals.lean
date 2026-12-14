module

public import VCSimpler.ColoredSquare
public import VCSimpler.ChartEmbedding
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.Rev

/-! # Interval charts with independent departures and arbitrary colors -/

@[expose] public section

namespace VCSimpler.Intervals

variable {n : ℕ}

def Interval (s : Finset (Fin n)) :=
  ∀ ⦃a b x⦄, a ∈ s → b ∈ s → a ≤ x → x ≤ b → x ∈ s

theorem splits {s : Finset (Fin n)} (hs : Interval s) (h : 1 < s.card) : Splits Interval s := by
  have ne : s.Nonempty := Finset.card_pos.mp (by omega)
  let a := s.min' ne
  let b := s.max' ne
  have ha : a ∈ s := s.min'_mem ne
  have hb : b ∈ s := s.max'_mem ne
  have ab : a < b := Finset.min'_lt_max'_of_card s h
  refine ⟨s.erase a,s.erase b,Finset.erase_subset ..,Finset.erase_subset ..,?_,?_,?_,
    Finset.card_erase_add_one ha,Finset.card_erase_add_one hb,?_⟩
  · intro u v x hu hv ux xv
    obtain ⟨ua,us⟩ := Finset.mem_erase.mp hu
    exact Finset.mem_erase.mpr ⟨((lt_of_le_of_ne (s.min'_le u us) (Ne.symm ua)).trans_le ux).ne',
      hs us (Finset.mem_erase.mp hv).2 ux xv⟩
  · intro u v x hu hv ux xv
    obtain ⟨vb,vs⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_erase.mpr ⟨(xv.trans_lt (lt_of_le_of_ne (s.le_max' v vs) vb)).ne,
      hs (Finset.mem_erase.mp hu).2 vs ux xv⟩
  · intro e
    have hx := Finset.mem_erase.mpr ⟨ab.ne,ha⟩
    rw [← e] at hx
    exact Finset.notMem_erase _ _ hx
  · intro v hv sub
    by_cases l : a ∈ v
    · have r : b ∉ v := fun r => sub.2 fun x hx => hv l r (s.min'_le x hx) (s.le_max' x hx)
      exact .inr fun x hx => Finset.mem_erase.mpr ⟨fun e => r (e ▸ hx),sub.1 hx⟩
    · exact .inl fun x hx => Finset.mem_erase.mpr ⟨fun e => l (e ▸ hx),sub.1 hx⟩

def tables (n : ℕ) : Tables (Fin n) where
  closed := Interval
  empty_closed := by simp [Interval]
  univ_closed := by simp [Interval]
  singleton_closed a := by
    intro u v x hu hv l r
    simp only [Finset.mem_singleton] at *
    exact le_antisymm (r.trans_eq hv) (hu ▸ l)
  inter_closed hu hv := by
    intro a b x ha hb l r
    simp only [Finset.mem_inter] at *
    exact ⟨hu ha.1 hb.1 l r,hv ha.2 hb.2 l r⟩
  binary := splits
  order := inferInstance
  row B x := if x ∈ B then 1 else 0
  row_pos hx := by simp [hx]
  row_outside hx := by simp [hx]

theorem grade {B : Finset (Fin n)} (h : B.Nonempty) : (tables n).grade B = 1 := by
  obtain ⟨x,hx⟩ := h
  exact le_antisymm (Finset.sup_le fun y hy => by simp [tables,hy])
    (by simpa [tables,hx] using (tables n).row_le_grade hx)

theorem lawful {B : Finset (Fin n)} {r : Fin n → ℕ∞} (h : ∀ x ∈ B, 1 ≤ r x) :
    (tables n).Lawful B r := by
  refine ⟨.inr ?_,fun x hx => (Tables.mem_threshold.mp hx).1,?_⟩
  · intro x hx
    rw [grade ⟨x,hx⟩,Nat.cast_one]
    exact min_eq_right (h x hx)
  · intro m _ x hx
    obtain ⟨hx,t⟩ := Tables.mem_threshold.mp hx
    exact Tables.mem_threshold.mpr ⟨hx,(ENat.natCast_le_natCast.mpr (Nat.le_succ m)).trans t⟩

theorem trace_eq {B V : Finset (Fin n)} (m : (tables n).MinimalOver B V) : B ∩ V = B :=
  m _ Finset.inter_subset_left (by simp)

theorem colors (c : Fin n → ℕ) : (tables n).ColorLaw c := by
  intro V B _ _ m x hx
  exact ⟨x,hx,(Finset.mem_inter.mp ((trace_eq m).symm ▸ hx : x ∈ B ∩ V)).2,rfl⟩

theorem legal : (tables n).Legal := by
  constructor
  · intro V W B _ hw
    exact Finset.inter_subset_inter_right hw
  · intro V R B _ hr
    change R ⊆ B ∩ V at hr
    exact ⟨R,hr.trans Finset.inter_subset_left,Finset.inter_eq_left.mpr (hr.trans Finset.inter_subset_right)⟩
  · intro V B _
    apply lawful
    intro x hx
    simp [tables,(Finset.mem_inter.mp hx).1]
  · intro V B _ hm
    rw [trace_eq hm]
    exact ⟨rfl,fun _ _ => rfl⟩
  · intro V B _ _ _ x hx
    have hb := (Finset.mem_inter.mp hx).1
    rw [grade ⟨x,hb⟩]
    simp [tables,hb]

variable {ξ : Ordinal.{0}}

noncomputable def chart (pos : 0 < ξ) (t : Fin n → Prop) [DecidablePred t] : Chart (Fin n) ξ where
  tables := tables n
  legal := legal
  label x := if t x then none else some (0,1)
  visible x := by by_cases h : t x <;> simp [h,Stamp.project,pos]
  blocks β _ := by
    apply lawful
    intro x _
    by_cases h : t x <;> by_cases e : 0 = β <;> simp [h,Stamp.offset,e]

end VCSimpler.Intervals
