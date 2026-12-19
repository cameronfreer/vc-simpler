module

public import VCSimpler.FO.FaceCompletionPadding
public import VCSimpler.FO.SupportRow
import Mathlib.Logic.Equiv.Fintype

/-! # Finite labelled stages in fixed ambient point coordinates
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceCompletion
open Finset UnsignedCode System.LinearLabels Union.Rounds Completion
open scoped Classical
noncomputable section

variable {J : Type} [LinearOrder J] {a c d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
  {P Q R : Stage J}

open SupportGrade SupportRow
variable {X : Type} [DecidableEq X] {I H : Finset ℕ} {j : ℕ} {B C : Finset X}
  {f : Fin P.n ↪ X} {g : Fin Q.n ↪ X}

section Placement
variable (p : Data (Fin c)) (f : Fin c ↪ X)

noncomputable def placedEntry (U : Finset (Fin c)) (x : X) : ℕ :=
  if h : x ∈ Set.range f then p.row U h.choose else 0

private theorem placedEntry_eq (U : Finset (Fin c)) (x : Fin c) :
    placedEntry p f U (f x) = p.row U x := by
  have h : f x ∈ Set.range f := ⟨x,rfl⟩
  simp only [placedEntry,dite_eq_left h,f.injective h.choose_spec]

/-- A table on the ambient space, testing only parts inside the given side. -/
noncomputable def place : Data X where
  part B := ∃ U, p.part U ∧ U.map f = B
  grade B := if h : ∃ U : Finset (Fin c), U.map f = B then p.grade h.choose else B.card
  row B := if h : ∃ U : Finset (Fin c), U.map f = B then placedEntry p f h.choose else fun x => if x ∈ B then B.card else 0
  empty := by
    split
    · rename_i h
      have eq : h.choose = ∅ := map_injective f (h.choose_spec.trans (map_empty f).symm)
      rw [eq,p.empty]
    · exact card_empty
  bound B := by
    split
    · rename_i h
      exact (p.bound _).trans (le_of_eq ((card_map ..).symm.trans (congrArg Finset.card h.choose_spec)))
    · exact le_rfl
  positive := by
    intro B x hx
    split
    · rename_i h
      rw [← h.choose_spec] at hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      rw [placedEntry_eq]
      exact p.positive hy
    · dsimp only; rw [ite_eq_left hx]; exact card_pos.mpr ⟨x,hx⟩
  le := by
    intro B x hx
    split
    · rename_i h
      rw [← h.choose_spec] at hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      rw [placedEntry_eq]
      exact p.le hy
    · dsimp only; rw [ite_eq_left hx]
  outside := by
    intro B x hx
    split
    · rename_i h
      unfold placedEntry
      split
      · rename_i hy
        apply p.outside
        intro bad
        apply hx
        rw [← h.choose_spec]
        exact mem_map.mpr ⟨_,bad,hy.choose_spec⟩
      · rfl
    · exact ite_eq_right hx


theorem place_part (B) : (place p f).part (B.map f) ↔ p.part B := by
  constructor
  · rintro ⟨U,h,e⟩; exact map_injective f e ▸ h
  · exact fun h => ⟨B,h,rfl⟩

theorem place_grade (B) : (place p f).grade (B.map f) = p.grade B := by
  have h : ∃ U : Finset (Fin c), U.map f = B.map f := ⟨B,rfl⟩
  simp only [place,dite_eq_left h,map_injective f h.choose_spec]

theorem place_row (B x) : (place p f).row (B.map f) (f x) = p.row B x := by
  have h : ∃ U : Finset (Fin c), U.map f = B.map f := ⟨B,rfl⟩
  simp only [place,dite_eq_left h,map_injective f h.choose_spec,placedEntry_eq]

theorem place_cuts (B t) : (place p f).cuts (B.map f) t = (p.cuts B t).map f := by
  rw [Data.cuts,Data.cuts,filter_map]
  exact congrArg (Finset.map f) (filter_congr fun _ _ => by rw [Function.comp_apply,place_row])

theorem place_closed (h : Laws p) : InterClosed (place p f).part := by
  rintro _ _ ⟨U,u,rfl⟩ ⟨V,v,rfl⟩
  rw [← map_inter,place_part]
  exact h.inter u v

theorem place_change {U V} (h : Change p.part p.grade U V) :
    Change (place p f).part (place p f).grade (U.map f) (V.map f) := by
  refine ⟨map_subset_map.mpr h.1,?_⟩
  rintro _ _ ⟨A,a,rfl⟩ ⟨E,e,rfl⟩ sub grade fix
  rw [← map_inter,← map_inter,place_grade,place_grade] at grade
  rw [← map_inter,← map_inter] at fix ⊢
  exact congrArg (Finset.map f) (h.2 a e (map_subset_map.mp sub) grade (map_injective f fix))

theorem place_legal {U r} (h : Legal p.part p.grade p.cuts U r) :
    Legal (place p f).part (place p f).grade (place p f).cuts
      (U.map f) (fun t => (r t).map f) := by
  refine ⟨fun t ht => congrArg (Finset.map f) (h.positive t ht),
    fun t => map_subset_map.mpr (h.nested t),?_,?_,?_⟩
  · rw [place_grade]
    rcases h.cap with low | high
    · exact .inl fun t ht => by rw [low _ ht,place_cuts]
    · exact .inr fun t ht => congrArg (Finset.map f) (high t ht)
  · rw [place_grade]; exact place_change _ _ h.start
  · rw [place_grade]; exact fun t ht => place_change _ _ (h.step t ht)

theorem enum_place {m : ℕ} (e : Fin m ↪ Fin c) :
    enumerate (place p f) (e.trans f) = enumerate p e := by
  have a : (enumerate (place p f) (e.trans f)).part = (enumerate p e).part := by
    funext U
    simp only [enumerate,← map_map,place_part]
  have b : (enumerate (place p f) (e.trans f)).grade = (enumerate p e).grade := by
    funext U
    simp only [enumerate,← map_map,place_grade]
  have d : (enumerate (place p f) (e.trans f)).row = (enumerate p e).row := by
    funext U x
    simp only [enumerate,← map_map,Function.Embedding.trans_apply,place_row]
  generalize enumerate (place p f) (e.trans f) = q, enumerate p e = r at *
  cases q; cases r
  dsimp only at a b d
  cases a; cases b; cases d; rfl

end Placement

theorem place_presented (P : Stage J) (f : Fin P.n ↪ X)
    (p : (place P.p f).part B) : Union.Presented (place P.p f) B := by
  obtain ⟨U,u,rfl⟩ := p
  have le : U.card ≤ P.n := by simpa using card_le_univ U
  rcases le.eq_or_lt with eq | lt
  · have un : U = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [eq])
    subst U
    refine ⟨P.n,f,rfl,?_⟩
    have e := enum_place P.p f (Function.Embedding.refl _)
    have a : (Function.Embedding.refl _).trans f = f := by ext; rfl
    rw [a] at e
    rw [e]
    have pull : P.p = enumerate P.p (Function.Embedding.refl _) :=
      (Embedding.refl _ P.laws.whole).eq_pullback
    exact pull ▸ P.laws
  · let i := Embedding.ofPart u
    refine ⟨U.card,i.toEmbedding.trans f,?_,?_⟩
    · rw [← map_map]; exact congrArg (Finset.map f) (Embedding.range_ofPart u)
    rw [enum_place]
    have e : P.p.onPart U = enumerate P.p i.toEmbedding := i.eq_pullback
    rw [← e]; exact (P.proper _ lt _ i).laws

theorem place_keep {k : Keep P Q} (comm : k.f.trans g = f)
    (small : B ⊆ univ.map f) (lt : B.card < P.n) :
    Union.SameOn (place P.p f) (place Q.p g) B := by
  have sub {C} (b : C ⊆ B) := b.trans small
  constructor
  · intro C c
    obtain ⟨U,_,rfl⟩ := subset_map_iff.mp (sub c)
    have sz := (card_le_card c).trans_lt lt
    rw [card_map] at sz
    rw [place_part,k.part U sz,← comm,← map_map,place_part]
  · intro C c
    obtain ⟨U,_,rfl⟩ := subset_map_iff.mp (sub c)
    rw [place_grade,← comm,← map_map,place_grade,k.grade]
  · intro C c x hx
    obtain ⟨U,_,rfl⟩ := subset_map_iff.mp (sub c)
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    rw [place_row,← comm,← map_map,Function.Embedding.trans_apply,place_row,k.row]

omit [DecidableEq X] in
theorem extend_coordinates [Infinite X] (k : Keep P Q) (f : Fin P.n ↪ X) :
    ∃ g : Fin Q.n ↪ X, k.f.trans g = f := by
  let e := (Fin.valEmbedding (n := Q.n)).trans (Infinite.natEmbedding X)
  obtain ⟨σ,agree⟩ := Equiv.Perm.exists_extending_pair (k.f.trans e) f
    (k.f.trans e).injective f.injective
  exact ⟨e.trans σ.toEmbedding,Function.Embedding.ext agree⟩

end
end VCSimpler.FO.Unsigned.FaceCompletion
