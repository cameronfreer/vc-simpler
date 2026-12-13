module

public import VCSimpler.Three
public import VCSimpler.TerminalTag

/-! # Classifying all process classes by stage and a countable tag -/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Set Cardinal

universe u
variable {M N : Type u} [chartLanguage.Structure M] [chartLanguage.Structure N]
  {ξ : Ordinal.{0}} {l : M → Stamp} {k : N → Stamp}

/-- A single round of arbitrary finite extensions transfers the entire rooted list. -/
theorem lists_equal {n} {xs : Fin n → M} {ys : Fin n → N}
    (r : Receiver ξ l) (s : Receiver ξ k)
    (bf : BFEquiv (L := chartLanguage) (ξ + ω) n xs ys)
    {m} (D : Chart (Fin (n+m)) ξ) :
    (∃ a, Occurs l D (Fin.append xs a)) ↔ ∃ b, Occurs k D (Fin.append ys b) := by
  have go {U V : Type u} [chartLanguage.Structure U] [chartLanguage.Structure V]
      {p : U → Stamp} {q : V → Stamp} {v : Fin n → U} {w : Fin n → V}
      (i : Receiver ξ p) (j : Receiver ξ q)
      (h : BFEquiv (L := chartLanguage) (ξ + ω) n v w)
      (a : Fin m → U) (o : Occurs p D (Fin.append v a)) : ∃ b, Occurs q D (Fin.append w b) := by
    obtain ⟨b,hb⟩ := BFEquiv.exists_bfEquiv_append (β := ξ) m
      (h.mono (add_le_add_right (natCast_lt_omega0 m).le ξ)) a
    exact ⟨b,(depth_iff i j o).mp hb⟩
  exact ⟨fun ⟨a,o⟩ => go r s bf a o,fun ⟨b,o⟩ => go s r bf.symm b o⟩

theorem HasKey.transfer {a : Key ξ} (h : HasKey l a) (r : Receiver ξ l) (s : Receiver ξ k)
    (f : LevelLE (ξ + ω) M N) (g : LevelLE (ξ + ω) N M) : HasKey k a := by
  cases a with
  | inl p =>
    obtain ⟨xs,o,det⟩ := h
    obtain ⟨ys,bf⟩ := f _ xs
    exact ⟨ys,(depth_iff r s o).mp (bf.mono le_self_add),det.transfer r s bf⟩
  | inr K =>
    intro n A ys o _ m D fit lab
    obtain ⟨xs,bf⟩ := g n ys
    exact (lists_equal s r bf D).trans (h n A xs ((depth_iff s r o).mp (bf.mono le_self_add))
      (empty_subset _) m D fit lab)

/-- The same test works at countable and uncountable stages. -/
theorem potential_iff_lists (r : Receiver ξ l) (s : Receiver ξ k)
    (stop : ¬ Reaches M (Order.succ ξ) ∨ ¬ Reaches N (Order.succ ξ)) :
    PotentialIso (L := chartLanguage) M N ↔ LevelLE (ξ + ω) M N ∧ LevelLE (ξ + ω) N M := by
  refine ⟨fun p => ⟨.of_potential p _,.of_potential p.symm _⟩,fun ⟨f,g⟩ => ?_⟩
  rcases stop with h|h
  · obtain ⟨a,key⟩ := terminal_key r h
    exact potential_of_tag r s key (key.transfer r s f g) rfl
  · obtain ⟨a,key⟩ := terminal_key s h
    exact potential_of_tag r s (key.transfer s r g f) key rfl

def Describes (M : Type u) [chartLanguage.Structure M] (ξ : Ordinal.{0}) (t : Tag) :=
  ∃ l : M → Stamp, Receiver ξ l ∧ ∃ a : Key ξ, HasKey l a ∧ tag a = t

theorem description (base : Reaches M 0) :
    ∃ ξ < ω_ 2, ¬ Reaches M (Order.succ ξ) ∧ ∃ t, Describes M ξ t := by
  obtain ⟨ξ,lt,⟨l,r⟩,stop⟩ := base.last_any
  obtain ⟨a,h⟩ := terminal_key r stop
  exact ⟨ξ,lt,stop,tag a,l,r,a,h,rfl⟩

theorem potential_iff_description (base : Reaches M 0) (base' : Reaches N 0) :
    PotentialIso (L := chartLanguage) M N ↔
      ∃ ξ < ω_ 2, ∃ t, Describes M ξ t ∧ Describes N ξ t := by
  constructor
  · intro p
    obtain ⟨α,lt,⟨l,r⟩,stop⟩ := base.last_any
    obtain ⟨β,lt',⟨k,s⟩,stop'⟩ := base'.last_any
    rcases le_total α β with le|le
    · obtain ⟨a,h⟩ := terminal_key r stop
      have v := receiver_project s le
      exact ⟨α,lt,tag a,⟨l,r,a,h,rfl⟩,_,v,a,
        h.transfer r v (.of_potential p _) (.of_potential p.symm _),rfl⟩
    · obtain ⟨a,h⟩ := terminal_key s stop'
      have u := receiver_project r le
      exact ⟨β,lt',tag a,⟨_,u,a,h.transfer s u (.of_potential p.symm _) (.of_potential p _),rfl⟩,
        k,s,a,h,rfl⟩
  · rintro ⟨_,_,_,⟨_,u,_,ha,rfl⟩,_,v,_,hb,e⟩
    exact potential_of_tag u v ha hb e.symm

end VCSimpler.Reading

namespace VCSimpler.Scott

open Cardinal Ordinal Reading

universe u

abbrev AllProcesses := Classes (fun _ : Model.{u} => True)

/-- No countability hypothesis on the underlying models. -/
theorem all_processes_le : #AllProcesses.{u} ≤ ℵ_ 2 := by
  have spec (q : AllProcesses.{u}) :
      ∃ p : Set.Iio (ω_ (2 : Ordinal.{0})) × Tag, Describes q.out.val.carrier p.1 p.2 := by
    obtain ⟨ξ,h,_,t,d⟩ := description q.out.val.base
    exact ⟨(⟨ξ,h⟩,t),d⟩
  choose code witness using spec
  have inj : Function.Injective code := by
    intro p q eq
    have k := witness p
    rw [eq] at k
    have h := (potential_iff_description p.out.val.base q.out.val.base).mpr
      ⟨_,(code q).1.property,_,k,witness q⟩
    rw [← Quotient.out_eq p,← Quotient.out_eq q]
    exact Quotient.sound h
  have small : #Tag ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  have h := Cardinal.lift_mk_le_lift_mk_of_injective inj
  rw [mk_prod,cardinalMk_Iio,card_omega] at h
  apply Cardinal.lift_le.{1,_}.mp
  apply h.trans
  simp only [Cardinal.lift_mul,Cardinal.lift_aleph,Ordinal.lift_ofNat]
  apply mul_le_of_le (aleph0_le_aleph _) le_rfl
  exact (Cardinal.lift_le_aleph0.mpr (Cardinal.lift_le_aleph0.mpr small)).trans (aleph0_le_aleph _)

end VCSimpler.Scott
