module

public import VCSimpler.FO.AuxiliaryEffectiveLegalTables

/-! # Primitive recursive embeddings of induced unmarked diagrams -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveLegal

open EffectiveDiagram Primrec Encodable

open FirstOrder FirstOrder.Language

abbrev Slots := List ℕ × EffectiveDiagram.Table
abbrev PairInput := ℕ × ℕ × ℕ × Slots × Slots

/-- An assignment is indexed by the original slot number, even for a
sparse list. It must preserve and reflect every retained relation. -/
def embedding (h : ℕ) (src dst : Slots) (f : List ℕ) : Prop :=
  (∀ x ∈ src.1, atSlot f x ∈ dst.1) ∧
  (∀ x ∈ src.1, ∀ y ∈ src.1, atSlot f x = atSlot f y → x = y) ∧
  (∀ s ∈ symbols h, ∀ a ∈ vectors src.1 s.1,
    holds dst.2 (s,a.map (atSlot f)) = holds src.2 (s,a))

/-- The extra target value is padding for unused source positions.
This also works when the target has no slots. -/
def embeds (p : PairInput) : Prop :=
  ∃ f ∈ tuples (p.2.2.1+1) p.2.1, embedding p.1 p.2.2.2.1 p.2.2.2.2 f

section
variable {α : Type} [Primcodable α]

theorem prSymbols {h : α → ℕ} (hh : Primrec h) :
    Primrec fun a => symbols (h a) := primrec_symbols.comp hh

theorem prTuples {m n : α → ℕ} (hm : Primrec m) (hn : Primrec n) :
    Primrec fun a => tuples (m a) (n a) := primrec_tuples.comp hm hn

theorem prMapSlots {l f : α → List ℕ} (hl : Primrec l) (hf : Primrec f) :
    Primrec fun a => (l a).map (atSlot (f a)) :=
  list_map hl (to₂ (prAtSlot (hf.comp fst) snd))

theorem prHolds {t : α → EffectiveDiagram.Table} {s : α → Symbol} {l : α → List ℕ}
    (ht : Primrec t) (hs : Primrec s) (hl : Primrec l) :
    Primrec fun a => holds (t a) (s a,l a) := primrec_holds.comp ht (hs.pair hl)

end

theorem primrec_embeds : PrimrecPred embeds := by
  change PrimrecPred (fun p => embeds p)
  unfold embeds embedding
  repeat' with_reducible first
    | apply prId
    | apply someSlot
    | apply allSlots
    | apply PrimrecPred.and
    | apply implies
    | apply prEq
    | apply prMem
    | apply prAtSlot
    | apply prVec
    | apply prSymbols
    | apply prTuples
    | apply prMapSlots
    | apply prHolds
    | apply prSucc
    | apply EffectiveLegal.left
    | apply EffectiveLegal.right

variable {M N : Type} {m n h : ℕ} {e : M ↪ Fin m} {g : N ↪ Fin n}
  {T S : EffectiveDiagram.Table} {d r f : List ℕ}

private theorem mapped_tuple (F : M → N)
    (agree : ∀ x, atSlot f (number e x) = number g (F x))
    {k : ℕ} (a : Fin k → M) :
    (List.ofFn (number e ∘ a)).map (atSlot f) = List.ofFn (number g ∘ (F ∘ a)) := by
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => agree (a i))

theorem embedding_iff (a : Spans e d) (b : Spans g r)
    (ht : T ∈ tables h m) (hs : S ∈ tables h n) :
    embedding h (d,T) (r,S) f ↔
      letI := (read (number e) h T).model
      letI := (read (number g) h S).model
      ∃ F : M ↪[lang] N, ∀ x, atSlot f (number e x) = number g (F x) := by
  let _ := (read (number e) h T).model
  let _ := (read (number g) h S).model
  simp only [embedding,all_span a,all_vectors a,(number e).injective.eq_iff]
  constructor
  · rintro ⟨land,inj,pres⟩
    have ex : ∀ x, ∃ y, atSlot f (number e x) = number g y := by
      intro x
      obtain ⟨y,hy⟩ := (b _).mp (land x)
      exact ⟨y,hy.symm⟩
    choose F eq using ex
    have hi : Function.Injective F := fun x y he =>
      inj x y ((eq x).trans ((congrArg (number g) he).trans (eq y).symm))
    refine ⟨{ toEmbedding := ⟨F,hi⟩, map_fun' := fun {_} u => (nomatch u),
              map_rel' := ?_ },eq⟩
    intro k s v
    by_cases mem : (⟨k,s⟩ : EffectiveDiagram.Relation) ∈ unmarkedSymbols h
    · have z := pres _ ((symbolCode_mem _ _).mpr mem) v
      change holds S (symbolCode ⟨k,s⟩,(List.ofFn (number e ∘ v)).map (atSlot f)) =
        holds T (symbolCode ⟨k,s⟩,List.ofFn (number e ∘ v)) at z
      rw [mapped_tuple F eq v] at z
      rw [read_rel _ hs,read_rel _ ht]
      exact iff_of_eq (congrArg (· = true) z)
    · exact ⟨fun p => (mem p.choose).elim,fun p => (mem p.choose).elim⟩
  · rintro ⟨F,eq⟩
    refine ⟨fun x => (b _).mpr ⟨F x,(eq x).symm⟩,?_,?_⟩
    · intro x y z
      rw [eq,eq] at z
      exact F.injective ((number g).injective z)
    · intro s mem
      obtain ⟨⟨k,s⟩,_,rfl⟩ := (mem_symbols _ _).mp mem
      change ∀ v : Fin k → M,
        holds S (symbolCode ⟨k,s⟩,(List.ofFn (number e ∘ v)).map (atSlot f)) =
        holds T (symbolCode ⟨k,s⟩,List.ofFn (number e ∘ v))
      intro v
      rw [mapped_tuple F eq v]
      have z : (read (number g) h S).model.RelMap s (F ∘ v) ↔
          (read (number e) h T).model.RelMap s v := F.map_rel' s v
      rw [read_rel _ hs,read_rel _ ht] at z
      exact Bool.eq_iff_iff.mpr z

theorem embeds_iff (a : Spans e d) (b : Spans g r)
    (ht : T ∈ tables h m) (hs : S ∈ tables h n) :
    embeds (h,m,n,(d,T),(r,S)) ↔
      letI := (read (number e) h T).model
      letI := (read (number g) h S).model
      Nonempty (M ↪[lang] N) := by
  let _ := (read (number e) h T).model
  let _ := (read (number g) h S).model
  constructor
  · rintro ⟨f,_,hf⟩
    obtain ⟨F,_⟩ := (embedding_iff a b ht hs).mp hf
    exact ⟨F⟩
  · rintro ⟨F⟩
    let z : M → Fin (n+1) := fun x => (g (F x)).castSucc
    let u : Fin m → Fin (n+1) := Function.extend e z (fun _ => Fin.last n)
    let f : List ℕ := List.ofFn fun i => (u i).val
    refine ⟨f,mem_tuples.mpr ⟨List.length_ofFn,?_⟩,(embedding_iff a b ht hs).mpr ⟨F,?_⟩⟩
    · intro j hj
      obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hj
      exact (u i).isLt
    · intro x
      have eq : u (e x) = z x := e.injective.extend_apply _ _ _
      exact (atSlot_ofFn (fun i => (u i).val) (e x)).trans (congrArg Fin.val eq)

end VCSimpler.FO.Auxiliary.EffectiveLegal
