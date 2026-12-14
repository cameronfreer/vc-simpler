module

public import VCSimpler.FO.AuxiliaryEffectiveMapsScheme
public import VCSimpler.FO.AuxiliaryEffectivePermittedFamily

/-! # Effective universal presentation of block transport -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti
open EffectiveSearch

namespace Transport

open EffectiveMaps EffectiveLegal

variable {M : Type} [lang.Structure M] {n h k : ℕ} [NeZero n]

theorem push (f : Fin k ↪ M) (hn : n < h) (z t : Fin k)
    (a : Family n (width n) (Fin k)) (y : Family n (width (n+1)) (Fin k))
    (b : @BlockTransport _ (Restriction.diagram h f).model n _ z t a y) :
    BlockTransport n (f z) (f t) (fun i => f ∘ a i) (fun i => f ∘ y i) := by
  let _ := (Restriction.diagram h f).model
  obtain ⟨src,dst,eq⟩ := b
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq⟩ := src p ((Restriction.edge_iff hn.le f _ t).mpr hp)
    exact ⟨q,((Restriction.transfer_iff h f n z _ _).mp hq).2⟩
  · intro q hq
    obtain ⟨p,hp⟩ := dst q ((Restriction.edge_iff (Nat.succ_le_of_lt hn) f _ t).mpr hq)
    exact ⟨p,((Restriction.transfer_iff h f n z _ _).mp hp).2⟩
  · intro i same
    rw [Set.range_comp,Set.range_comp] at same ⊢
    rw [eq i (f.injective.image_injective same)]

theorem blocks_of_restrictions
    (ok : ∀ h k (f : Fin k ↪ M), ∀ (n : ℕ) [NeZero n], n < h →
      @MapBlockLaws n _ _ (Restriction.diagram h f).model) : MapBlockLaws n M := by
  intro z t s a y hs ht tr light
  have test (u v : M) : BlockTransport n z t a y ∧
      (Row n a u v ↔ Row (n+1) (Family.pad y) u v) := by
    obtain ⟨k,f,w,eq⟩ := Exclusion.factor (Sum.elim ![z,t,s,u,v]
      (Sum.elim (Function.uncurry a) (Function.uncurry y)))
    let l := fun i => w (.inl i)
    let A := fun i j => w (.inr (.inl (i,j)))
    let Y := fun i j => w (.inr (.inr (i,j)))
    have hz : f (l 0) = z := eq (.inl 0)
    have ht' : f (l 1) = t := eq (.inl 1)
    have hs' : f (l 2) = s := eq (.inl 2)
    have hu : f (l 3) = u := eq (.inl 3)
    have hv : f (l 4) = v := eq (.inl 4)
    have ha (i) : f ∘ A i = a i := funext fun j => eq (.inr (.inl (i,j)))
    have hy (i) : f ∘ Y i = y i := funext fun j => eq (.inr (.inr (i,j)))
    have hp : (fun i => f ∘ Family.pad Y i) = Family.pad y :=
      funext fun _ => hy _
    let _ := (Restriction.diagram (n+1) f).model
    have H : ∀ i, DefinedTransfer n (l 0) (A i) (Y i) := by
      intro i
      rw [Restriction.defined_iff f.injective (Nat.lt_succ_self n),hz,ha,hy]
      exact tr i
    have ha' (p : Fin n × Fin (width n)) :
        f (Function.uncurry A p) = Function.uncurry a p := eq (.inr (.inl p))
    obtain ⟨b,r⟩ := ok (n+1) k f n (Nat.lt_succ_self n) (l 0) (l 1) (l 2) A Y
      ((Restriction.threshold_iff _ f _ _).mpr ⟨Nat.zero_le _,hs'.symm ▸ hs⟩)
      ((Restriction.threshold_iff _ f _ _).mpr ⟨by omega,ht'.symm ▸ ht⟩) H (by
        intro i j ne
        rw [Restriction.weight_iff,ha',ha',hs']
        exact ⟨by omega,light i j (by rw [← ha',← ha']; exact f.injective.ne ne)⟩)
    have b' := push f (Nat.lt_succ_self n) _ _ _ _ b
    rw [hz,ht',funext ha,funext hy] at b'
    have r' := r (l 3) (l 4)
    rw [Restriction.row_iff,Restriction.row_iff,hu,hv,funext ha,hp,
      and_iff_right (Nat.le_succ _),and_iff_right le_rfl] at r'
    exact ⟨b',r'⟩
  exact ⟨(test z z).1,fun u v => (test u v).2⟩

def checkBlocks := levels blockMaps

theorem prBlocks : PrimrecPred checkBlocks := primrec_levels primrec_blockMaps

set_option synthInstance.maxSize 8192 in
@[instance_reducible] def decideBlocks : DecidablePred checkBlocks := by
  intro p
  unfold checkBlocks levels blockMaps defined transport same inside edge constant move
    EffectiveLegal.row threshold EffectiveLegal.weight
  infer_instance

end Transport

open Transport

def transportBlockTheory : lang.Theory := Exclusion.theory checkBlocks

def transportBlockFamily : AxiomFamily transportBlockTheory :=
  @Exclusion.family checkBlocks decideBlocks prBlocks

theorem transportBlock_forall_exists {σ : lang.Sentence} (h : σ ∈ transportBlockTheory) :
    ∃ k, ∃ φ : Form k, φ.IsExistential ∧ σ = φ.alls := Exclusion.forall_exists h

theorem model_transportBlock_iff (M : Type) [lang.Structure M] :
    M ⊨ transportBlockTheory ↔ M ⊨ mapBlockTheory := by
  let P : Exclusion.Property := fun h k S =>
    ∀ (n : ℕ) [NeZero n], n < h → @MapBlockLaws n _ (Fin k) S
  have ok : Exclusion.Checks checkBlocks P := by
    intro h k T ht
    let _ := (Exclusion.diagram h k T).model
    exact EffectiveMaps.levels_laws (P := fun n _ => MapBlockLaws n (Fin k))
      (EffectiveMaps.blockMaps_iff (Exclusion.spans_range k) ht)
  rw [transportBlockTheory, Exclusion.model_iff ok, model_mapBlock_iff]
  exact ⟨fun b _ _ => blocks_of_restrictions fun h k f => b h k f f.injective,
    fun b _ _ _ inj n _ hn => Restriction.blocks (b n) inj hn⟩

end VCSimpler.FO.Auxiliary.EffectiveDiagram
