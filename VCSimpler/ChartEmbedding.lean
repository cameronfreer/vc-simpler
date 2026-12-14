module

public import VCSimpler.Pullback
public import VCSimpler.LabelSupports
public import VCSimpler.Coding

/-! # Closed embeddings of labeled charts on arbitrary finite carriers -/

@[expose] public section

namespace VCSimpler.Chart

variable {splitParts : Prop} [policy : PartPolicy splitParts]

variable {A B C : Type} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]
  [DecidableEq C] [Fintype C] {ξ : Ordinal.{0}}

structure Embeds (c : Chart A ξ) (d : Chart B ξ) (f : A ↪ B) : Prop where
  closed (S : Finset A) : c.tables.closed S ↔ d.tables.closed (S.map f)
  order (S T : Finset A) : c.tables.Thin S T ↔ d.tables.Thin (S.map f) (T.map f)
  row (S : Finset A) (x : A) : x ∈ S → c.tables.row S x = d.tables.row (S.map f) (f x)
  label (x : A) : c.label x = d.label (f x)

theorem Embeds.comp {c : Chart A ξ} {d : Chart B ξ} {e : Chart C ξ} {f : A ↪ B} {g : B ↪ C}
    (h : c.Embeds d f) (k : d.Embeds e g) : c.Embeds e (f.trans g) where
  closed S := by simpa [Finset.map_map] using (h.closed S).trans (k.closed (S.map f))
  order S T := by simpa [Finset.map_map] using (h.order S T).trans (k.order (S.map f) (T.map f))
  row S x hx := by simpa [Finset.map_map] using (h.row S x hx).trans (k.row _ _ (Finset.mem_map_of_mem f hx))
  label x := (h.label x).trans (k.label _)

theorem Embeds.fits {n m} {c : Chart (Fin n) ξ} {d : Chart (Fin m) ξ} {f : Fin n ↪ Fin m}
    (h : c.Embeds d f) : BaseChart.Fits ⟨c.tables,c.legal⟩ ⟨d.tables,d.legal⟩ f :=
  ⟨f.injective,by simpa only [Finset.map_eq_image] using h.closed,
    by simpa only [Finset.map_eq_image] using h.order,by simpa only [Finset.map_eq_image] using h.row⟩

omit [DecidableEq A] in
theorem start_map (l : B → Stamp) (f : A ↪ B) (β) :
    (startingMask (l ∘ f) β).map f = startingMask l β ∩ (Finset.univ.map f) := by
  ext x
  simp only [Finset.mem_map,Finset.mem_inter,Finset.mem_univ,true_and,mem_startingMask,Function.comp_apply]
  constructor
  · rintro ⟨z,hz,rfl⟩; exact ⟨hz,z,rfl⟩
  · rintro ⟨hp,z,rfl⟩; exact ⟨z,hp,rfl⟩

noncomputable def restrict (c : Chart B ξ) (f : A ↪ B) (hv : c.tables.closed (Finset.univ.map f)) :
    Chart A ξ where
  tables := c.tables.pullback f hv
  legal := c.tables.legal_pullback f hv c.legal
  label := c.label ∘ f
  visible x := c.visible _
  blocks β hb := by
    apply Tables.lawful_pullback (r := fun x => (c.label x).offset β)
    rw [start_map]
    exact Tables.restrict_lawful c.legal hv (c.blocks β hb)

theorem restrict_embeds (c : Chart B ξ) (f : A ↪ B) (hv) : (c.restrict f hv).Embeds c f :=
  ⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ _ => rfl,fun _ => rfl⟩

noncomputable def reindex (c : Chart B ξ) (e : A ≃ B) : Chart A ξ :=
  c.restrict e.toEmbedding (by simpa using c.tables.univ_closed)

theorem reindex_embeds (c : Chart B ξ) (e : A ≃ B) : (c.reindex e).Embeds c e.toEmbedding :=
  c.restrict_embeds ..

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem map_inverse (e : A ≃ B) (S : Finset B) : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
  ext x; simp

theorem Embeds.inverse {c : Chart A ξ} {d : Chart B ξ} (e : A ≃ B) (h : c.Embeds d e.toEmbedding) :
    d.Embeds c e.symm.toEmbedding where
  closed S := by simpa only [map_inverse] using (h.closed (S.map e.symm.toEmbedding)).symm
  order S T := by simpa only [map_inverse] using (h.order (S.map e.symm.toEmbedding) (T.map e.symm.toEmbedding)).symm
  row S x hx := by simpa [map_inverse] using (h.row (S.map e.symm.toEmbedding) (e.symm x) (Finset.mem_map_of_mem _ hx)).symm
  label x := by simpa using (h.label (e.symm x)).symm

end VCSimpler.Chart
