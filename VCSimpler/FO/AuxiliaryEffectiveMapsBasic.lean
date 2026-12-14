module

public import VCSimpler.FO.AuxiliaryEffectiveMaps

/-! # Permutation invariance, uniqueness and totality of S4 transfers -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveMaps

open EffectiveDiagram EffectiveLegal Primrec Encodable

variable {M : Type} {m n k h : ℕ} {e : M ↪ Fin m} {d : List ℕ} {T : EffectiveDiagram.Table}
  {α : Type} [Primcodable α]

def bij (k : ℕ) (f : Vec) :=
  ∀ i ∈ List.range k, ∀ j ∈ List.range k, atSlot f i = atSlot f j → i = j

def permCode (σ : Equiv.Perm (Fin k)) := vec (Function.Embedding.refl _) σ

theorem perm_mem (k : ℕ) (f : Vec) :
    f ∈ vectors (List.range k) k ∧ bij k f ↔ ∃ σ : Equiv.Perm (Fin k), permCode σ = f := by
  let j := Function.Embedding.refl (Fin k)
  have span : Spans j (List.range k) := by
    intro i
    rw [List.mem_range]
    exact ⟨fun hi => ⟨⟨i,hi⟩,rfl⟩,fun ⟨a,eq⟩ => eq ▸ a.isLt⟩
  have test (g : Fin k → Fin k) : bij k (vec j g) ↔ Function.Injective g := by
    simp only [bij,all_fin,at_vec,(number j).injective.eq_iff,Fin.val_inj]
    exact ⟨fun b _ _ => b _ _,fun b _ _ h => b h⟩
  constructor
  · rintro ⟨mem,b⟩
    obtain ⟨g,rfl⟩ := (vectors_span span _ _).mp mem
    exact ⟨Equiv.ofBijective g ((test g).mp b).bijective_of_finite,rfl⟩
  · rintro ⟨σ,rfl⟩
    exact ⟨(vectors_span span _ _).mpr ⟨σ,rfl⟩,(test σ).mpr σ.injective⟩

theorem everyPerm (k : ℕ) (P : Vec → Prop) :
    (∀ f ∈ vectors (List.range k) k, bij k f → P f) ↔
      ∀ σ : Equiv.Perm (Fin k), P (permCode σ) := by
  constructor
  · intro a σ
    have h := (perm_mem k _).mpr ⟨σ,rfl⟩
    exact a _ h.1 h.2
  · intro a f h b
    obtain ⟨σ,rfl⟩ := (perm_mem k f).mp ⟨h,b⟩
    exact a σ

theorem somePerm (k : ℕ) (P : Vec → Prop) :
    (∃ f ∈ vectors (List.range k) k, bij k f ∧ P f) ↔
      ∃ σ : Equiv.Perm (Fin k), P (permCode σ) := by
  constructor
  · rintro ⟨f,h,b,p⟩
    obtain ⟨σ,rfl⟩ := (perm_mem k f).mp ⟨h,b⟩
    exact ⟨σ,p⟩
  · rintro ⟨σ,p⟩
    have h := (perm_mem k _).mpr ⟨σ,rfl⟩
    exact ⟨_,h.1,h.2,p⟩

theorem permute_vec (a : Fin k → M) (σ : Equiv.Perm (Fin k)) :
    (permCode σ).map (atSlot (vec e a)) = vec e (a ∘ σ) := by
  unfold permCode vec
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => at_vec a (σ i))

theorem prBij {k : α → ℕ} {f : α → Vec} (hk : Primrec k) (hf : Primrec f) :
    PrimrecPred fun p => bij (k p) (f p) := by
  unfold bij
  apply allSlots (prRange hk)
  apply allSlots ((prRange hk).comp fst)
  exact implies (prEq (prAtSlot (hf.comp (fst.comp fst)) (snd.comp fst))
    (prAtSlot (hf.comp (fst.comp fst)) snd)) (prEq (snd.comp fst) snd)

def basicMaps (i : ℕ) (d : Vec) (T : DB) :=
  (∀ z ∈ d, ∀ a ∈ vectors d (width (i+1)), ∀ y ∈ vectors d (width (i+2)),
    move T i z a y → ∃ t ∈ d, node T (i+1) z ∧ threshold T 1 t ∧
      listed T i a t ∧ (constant z y ∨ listed T (i+1) y t)) ∧
  (∀ z ∈ d, ∀ a ∈ vectors d (width (i+1)), ∀ y ∈ vectors d (width (i+2)),
    move T i z a y →
    ∀ f ∈ vectors (List.range (width (i+1))) (width (i+1)), bij (width (i+1)) f →
    ∀ g ∈ vectors (List.range (width (i+2))) (width (i+2)), bij (width (i+2)) g →
      move T i z (f.map (atSlot a)) (g.map (atSlot y))) ∧
  (∀ z ∈ d, ∀ a ∈ vectors d (width (i+1)), ∀ y ∈ vectors d (width (i+2)),
    ∀ r ∈ vectors d (width (i+2)), move T i z a y → move T i z a r →
      ∃ g ∈ vectors (List.range (width (i+2))) (width (i+2)),
        bij (width (i+2)) g ∧ r = g.map (atSlot y)) ∧
  (∀ z ∈ d, ∀ a ∈ vectors d (width (i+1)), ∀ t ∈ d,
    (node T (i+1) z ∧ threshold T 1 t ∧ edge T i a t) →
    ∃ y ∈ vectors d (width (i+2)), move T i z a y)

set_option maxHeartbeats 1200000 in
theorem primrec_basicMaps : PrimrecPred fun p : Sample => basicMaps p.1 p.2.1 p.2.2 := by
  unfold basicMaps constant
  repeat' with_reducible first
    | apply prId
    | apply allSlots
    | apply someSlot
    | apply PrimrecPred.and
    | apply PrimrecPred.or
    | apply implies
    | apply prEq
    | apply pr_node
    | apply pr_threshold
    | apply prEdge
    | apply prListed
    | apply prBij
    | apply prMapSlots
    | apply prMove
    | apply prVec
    | apply prWidth
    | apply prRange
    | apply prSucc
    | apply EffectiveLegal.left
    | apply EffectiveLegal.right
    | exact Primrec.const _

theorem basicMaps_iff (sp : Spans e d) (ht : T ∈ tables h m) (i : ℕ) :
    basicMaps i d T ↔ @MapLaws (i+1) inferInstance M (read (number e) h T).model := by
  let _ := (read (number e) h T).model
  simp only [basicMaps,all_span sp,some_span sp,everyVec sp,someVec sp,everyPerm,
    somePerm,permute_vec,vec_inj,move_iff ht,read_node ht,read_threshold ht,listed_iff ht,
    constant_iff,edge_iff ht]
  exact ⟨fun ⟨a,b,c,f⟩ => ⟨a,b,c,f⟩,fun a => ⟨a.typed,a.perm,a.unique,a.total⟩⟩

end VCSimpler.FO.Auxiliary.EffectiveMaps
