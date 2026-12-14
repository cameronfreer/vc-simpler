module

public import VCSimpler.FO.AuxiliaryEffectiveMaps

/-! # Coding families and all lists supported on their vertex union -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveMaps

open EffectiveDiagram EffectiveLegal Primrec Encodable

variable {M : Type} {m n k h : ℕ} {e : M ↪ Fin m} {d : List ℕ} {T : EffectiveDiagram.Table}
  {α : Type} [Primcodable α]

open EffectiveBlock (words primrec_words)

theorem mat_mem (sp : Spans e d) (n k : ℕ) (l : Rows) :
    l ∈ words (vectors d k) n ↔ ∃ a : Family n k M, mat e a = l := by
  induction n generalizing l with
  | zero =>
    simp only [words,List.mem_singleton]
    exact ⟨fun h => ⟨Fin.elim0,by simp [mat,h]⟩,by rintro ⟨a,rfl⟩; simp [mat]⟩
  | succ n ih =>
    rw [words,List.mem_flatMap]
    constructor
    · rintro ⟨r,hr,hx⟩
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hx
      obtain ⟨a,rfl⟩ := (vectors_span sp _ _).mp mem
      obtain ⟨b,rfl⟩ := (ih _).mp hr
      refine ⟨Fin.cons a b,?_⟩
      rw [mat,List.ofFn_succ]
      simp [mat,vec]
    · rintro ⟨b,rfl⟩
      rw [mat,List.ofFn_succ]
      exact ⟨_,(ih _).mpr ⟨fun i => b i.succ,rfl⟩,
        List.mem_map.mpr ⟨_,(vectors_span sp _ _).mpr ⟨b 0,rfl⟩,rfl⟩⟩

theorem everyMat (sp : Spans e d) (n k : ℕ) (P : Rows → Prop) :
    (∀ l ∈ words (vectors d k) n, P l) ↔ ∀ a : Family n k M, P (mat e a) := by
  refine ⟨fun b a => b _ ((mat_mem sp _ _ _).mpr ⟨a,rfl⟩),fun b l hl => ?_⟩
  obtain ⟨a,rfl⟩ := (mat_mem sp _ _ _).mp hl
  exact b a

def item (l : Rows) (j : ℕ) := l.getD j []

theorem item_mat (a : Family n k M) (j : Fin n) :
    item (mat e a) j.val = vec e (a j) := by
  rw [item,mat,List.getD_eq_getElem _ _ (by simp)]
  simp

theorem item_zero (a : Family (n+1) k M) :
    item (mat e a) 0 = vec e (a 0) := item_mat a 0

def duplicate (l : Rows) := item l 0 :: l

theorem duplicate_mat (a : Family (n+1) k M) :
    duplicate (mat e a) = mat e (Family.pad a) := by
  rw [duplicate,item_zero]
  symm
  rw [mat,List.ofFn_succ]
  simp [Family.pad,mat]

theorem point_mem (a : Family n k M) (x : M) :
    number e x ∈ (mat e a).flatten ↔ x ∈ Set.range (Function.uncurry a) := by
  simp only [mat,List.mem_flatten,List.mem_ofFn',Set.mem_range]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    obtain ⟨j,hj⟩ := (vec_mem _ _).mp h
    exact ⟨(i,j),hj⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,(vec_mem _ _).mpr ⟨j,rfl⟩⟩

theorem everyPoint (a : Family n k M) (P : ℕ → Prop) :
    (∀ x ∈ (mat e a).flatten, P x) ↔
      ∀ j : Fin n × Fin k, P (number e (Function.uncurry a j)) := by
  constructor
  · exact fun b j => b _ ((point_mem _ _).mpr ⟨j,rfl⟩)
  · intro b x hx
    obtain ⟨l,hl,mem⟩ := List.mem_flatten.mp hx
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hl
    exact (everyEntry (e := e) (a i) P).mpr (fun j => b (i,j)) x mem

def inside (v l : Vec) := ∀ x ∈ v, x ∈ l

theorem inside_iff (a : Family n k M) (v : Fin k → M) :
    inside (vec e v) (mat e a).flatten ↔ ∃ f, Family.select a f = v := by
  rw [← Family.supported_iff]
  simp only [inside,everyEntry,point_mem,Family.supported]
  exact ⟨by rintro b _ ⟨j,rfl⟩; exact b j,fun b j => b (Set.mem_range_self _)⟩

theorem allPick (sp : Spans e d) (a : Family n k M) (P : Vec → Prop) :
    (∀ v ∈ vectors d k, inside v (mat e a).flatten → P v) ↔
      ∀ f, P (vec e (Family.select a f)) := by
  rw [everyVec sp]
  constructor
  · exact fun b f => b _ ((inside_iff _ _).mpr ⟨f,rfl⟩)
  · intro b v h
    obtain ⟨f,rfl⟩ := (inside_iff _ _).mp h
    exact b f

theorem somePick (sp : Spans e d) (a : Family n k M) (P : Vec → Prop) :
    (∃ v ∈ vectors d k, inside v (mat e a).flatten ∧ P v) ↔
      ∃ f, P (vec e (Family.select a f)) := by
  rw [someVec sp]
  constructor
  · rintro ⟨v,h,p⟩
    obtain ⟨f,rfl⟩ := (inside_iff _ _).mp h
    exact ⟨f,p⟩
  · rintro ⟨f,p⟩
    exact ⟨_,(inside_iff _ _).mpr ⟨f,rfl⟩,p⟩

def same (a b : Vec) := inside a b ∧ inside b a

theorem same_iff (a b : Fin k → M) :
    same (vec e a) (vec e b) ↔ Set.range a = Set.range b := by
  simp only [same,inside,everyEntry,vec_mem]
  constructor
  · rintro ⟨u,v⟩
    exact Set.Subset.antisymm (by rintro _ ⟨i,rfl⟩; exact u i)
      (by rintro _ ⟨i,rfl⟩; exact v i)
  · intro eq
    exact ⟨fun i => eq ▸ Set.mem_range_self i,fun i => eq.symm ▸ Set.mem_range_self i⟩

theorem prWords {a : α → Rows} {n : α → ℕ} (ha : Primrec a) (hn : Primrec n) :
    Primrec fun p => words (a p) (n p) := primrec_words.comp ha hn

theorem prItem {a : α → Rows} {i : α → ℕ} (ha : Primrec a) (hi : Primrec i) :
    Primrec fun p => item (a p) (i p) := (list_getD []).comp ha hi

theorem prFlat {a : α → Rows} (ha : Primrec a) :
    Primrec fun p => (a p).flatten := list_flatten.comp ha

theorem prDuplicate {a : α → Rows} (ha : Primrec a) :
    Primrec fun p => duplicate (a p) := list_cons.comp (prItem ha (const 0)) ha

theorem prInside {a b : α → Vec} (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun p => inside (a p) (b p) := allSlots ha (prMem snd (hb.comp fst))

theorem prSame {a b : α → Vec} (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun p => same (a p) (b p) := (prInside ha hb).and (prInside hb ha)

end VCSimpler.FO.Auxiliary.EffectiveMaps
