module

public import VCSimpler.FO.AuxiliaryEffectiveTransferAtoms

/-! # Ordered finite conjunctions and disjunctions over the permutations in S4 -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TauCeti Primrec
open EffectiveSearch EffectiveLegal EffectiveMaps

namespace Transfer

variable {α : Type} [Primcodable α] {n k i : ℕ}

local instance (k : ℕ) (f : Vec) : Decidable (bij k f) := by
  unfold bij
  infer_instance

/-- Ordered list of all permutation vectors of length `k`. -/
def permutations (k : ℕ) : List Vec :=
  (vectors (List.range k) k).filter (fun f => decide (bij k f))

theorem primrec_permutations : Primrec permutations := by
  have b : PrimrecRel (fun f k => bij k f) := prBij snd fst
  exact b.listFilter.comp (primrec_vectors.comp list_range Primrec.id) Primrec.id

theorem mem_permutations (k : ℕ) (f : Vec) :
    f ∈ permutations k ↔ ∃ σ : Equiv.Perm (Fin k), permCode σ = f := by
  rw [permutations,List.mem_filter,decide_eq_true_eq,perm_mem]

def everyOrder (n k : ℕ) (f : Vec → ℕ) :=
  conjoin n ((permutations k).map f)

def someOrder (n k : ℕ) (f : Vec → ℕ) :=
  FormulaCode.not (everyOrder n k fun p => FormulaCode.not (f p))

theorem primrec_everyOrder {m l : α → ℕ} {f : α → Vec → ℕ}
    (hm : Primrec m) (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec fun p => everyOrder (m p) (l p) (f p) :=
  primrec_conjoin.comp hm (list_map (primrec_permutations.comp hl) hf)

theorem primrec_someOrder {m l : α → ℕ} {f : α → Vec → ℕ}
    (hm : Primrec m) (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec fun p => someOrder (m p) (l p) (f p) :=
  FormulaCode.primrec_not.comp (primrec_everyOrder hm hl
    (to₂ (FormulaCode.primrec_not.comp (hf.comp fst snd))))

theorem codes_everyOrder (f : Vec → ℕ) (R : Equiv.Perm (Fin k) → Sem n)
    (h : ∀ σ, Codes n (f (permCode σ)) (R σ)) :
    Codes n (everyOrder n k f) (fun M _ v => ∀ σ, R σ M v) := by
  refine codes_family _ (fun σ => f (permCode σ)) R ?_ h
  intro c
  rw [List.mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨σ,rfl⟩ := (mem_permutations k p).mp hp
    exact ⟨σ,rfl⟩
  · rintro ⟨σ,rfl⟩
    exact ⟨_,(mem_permutations k _).mpr ⟨σ,rfl⟩,rfl⟩

theorem codes_someOrder (f : Vec → ℕ) (R : Equiv.Perm (Fin k) → Sem n)
    (h : ∀ σ, Codes n (f (permCode σ)) (R σ)) :
    Codes n (someOrder n k f) (fun M _ v => ∃ σ, R σ M v) := by
  refine (codes_everyOrder (fun p => FormulaCode.not (f p)) (fun σ M _ v => ¬ R σ M v)
    (fun σ => (h σ).neg)).neg.congr ?_
  intro M _ v
  simp

theorem permute_slots (a : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    (permCode σ).map (atSlot (slots a)) = slots (a ∘ σ) :=
  permute_vec (e := Function.Embedding.refl _) a σ

/-- Both lists of a recorded transfer can be reordered independently. -/
def ordersCode (n i z : ℕ) (a y : Vec) :=
  everyOrder n (width (i+1)) fun p => everyOrder n (width (i+2)) fun q =>
    transferAtomCode n i z (p.map (atSlot a)) (q.map (atSlot y))

theorem primrec_ordersCode {m j z : α → ℕ} {a y : α → Vec}
    (hm : Primrec m) (hj : Primrec j) (hz : Primrec z) (ha : Primrec a) (hy : Primrec y) :
    Primrec fun p => ordersCode (m p) (j p) (z p) (a p) (y p) := by
  have proj : Primrec fun p : (α × Vec) × Vec => p.1.1 := fst.comp fst
  exact primrec_everyOrder hm (prWidth (prSucc hj)) (to₂
    (primrec_everyOrder (hm.comp fst) (prWidth (prSucc (prSucc (hj.comp fst)))) (to₂
      (primrec_transferAtomCode (hm.comp proj) (hj.comp proj) (hz.comp proj)
        (prMapSlots (snd.comp fst) (ha.comp proj)) (prMapSlots snd (hy.comp proj))))))

theorem codes_orders (z : Fin n) (a : Fin (width (i+1)) → Fin n)
    (y : Fin (width (i+2)) → Fin n) :
    Codes n (ordersCode n i z (slots a) (slots y))
      (fun _ _ v => ∀ (σ : Equiv.Perm (Fin (width (i+1))))
        (τ : Equiv.Perm (Fin (width (i+2)))),
          transfer (i+1) (v z) ((v ∘ a) ∘ σ) ((v ∘ y) ∘ τ)) := by
  unfold ordersCode
  refine codes_everyOrder _ (fun σ _ _ v => ∀ τ : Equiv.Perm (Fin (width (i+2))),
    transfer (i+1) (v z) ((v ∘ a) ∘ σ) ((v ∘ y) ∘ τ)) ?_
  intro σ
  refine codes_everyOrder _ (fun τ _ _ v =>
    transfer (i+1) (v z) ((v ∘ a) ∘ σ) ((v ∘ y) ∘ τ)) ?_
  intro τ
  rw [permute_slots,permute_slots]
  exact codes_transferAtom z (a ∘ σ) (y ∘ τ)

/-- Any other output for the same listing is a permutation of this one. -/
def uniqueCode (n i z : ℕ) (a y y' : Vec) :=
  FormulaCode.imp (transferAtomCode n i z a y')
    (someOrder n (width (i+2)) fun q => sameCode n (width (i+2)) y' (q.map (atSlot y)))

theorem primrec_uniqueCode {m j z : α → ℕ} {a y y' : α → Vec}
    (hm : Primrec m) (hj : Primrec j) (hz : Primrec z) (ha : Primrec a)
    (hy : Primrec y) (hy' : Primrec y') :
    Primrec fun p => uniqueCode (m p) (j p) (z p) (a p) (y p) (y' p) := by
  have w := prWidth (prSucc (prSucc hj))
  exact FormulaCode.primrec₂_imp.comp (primrec_transferAtomCode hm hj hz ha hy')
    (primrec_someOrder hm w (to₂ (primrec_sameCode (hm.comp fst) (w.comp fst)
      (hy'.comp fst) (prMapSlots snd (hy.comp fst)))))

theorem codes_unique (z : Fin n) (a : Fin (width (i+1)) → Fin n)
    (y y' : Fin (width (i+2)) → Fin n) :
    Codes n (uniqueCode n i z (slots a) (slots y) (slots y'))
      (fun _ _ v => transfer (i+1) (v z) (v ∘ a) (v ∘ y') →
        ∃ τ : Equiv.Perm (Fin (width (i+2))), v ∘ y' = (v ∘ y) ∘ τ) := by
  unfold uniqueCode
  refine (codes_transferAtom z a y').imp
    (codes_someOrder _ (fun τ _ _ v => v ∘ y' = (v ∘ y) ∘ τ) ?_)
  intro τ
  rw [permute_slots]
  exact codes_same y' (y ∘ τ)

end Transfer

end VCSimpler.FO.Auxiliary.EffectiveDiagram
