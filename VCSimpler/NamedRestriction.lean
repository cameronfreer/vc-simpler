module

public import VCSimpler.ChartEmbedding
public import VCSimpler.Reading

/-! # Recovering the labeled restriction at a named finite embedding -/

@[expose] public section

namespace VCSimpler

variable {n m : ℕ} {ξ : Ordinal.{0}}

theorem Tables.ext_data {X : Type} [DecidableEq X] [Fintype X] {p q : Tables X}
    (closed : ∀ V, p.closed V ↔ q.closed V) (order : ∀ B W, p.Thin B W ↔ q.Thin B W)
    (row : ∀ B x, x ∈ B → p.row B x = q.row B x) : p = q := by
  have hc := funext fun V => propext (closed V)
  have ho : p.order = q.order := PartialOrder.ext order
  have hr : p.row = q.row := by
    funext B x
    by_cases hx : x ∈ B
    · exact row B x hx
    · rw [p.row_outside hx,q.row_outside hx]
  cases p; cases q; cases hc; cases ho; cases hr; rfl

namespace BaseChart.Fits

variable {a : BaseChart n} {D : Chart (Fin m) ξ} {f : Fin n → Fin m}

theorem closed_image (h : a.Fits D.base f) : D.tables.closed (Finset.univ.map ⟨f,h.1⟩) := by
  rw [Finset.map_eq_image]; exact (h.2.1 _).mp a.val.univ_closed

noncomputable def subchart (h : a.Fits D.base f) : Chart (Fin n) ξ :=
  D.restrict ⟨f,h.1⟩ h.closed_image

theorem subchart_tables (h : a.Fits D.base f) : h.subchart.tables = a.val := by
  let e : Fin n ↪ Fin m := ⟨f,h.1⟩
  symm
  apply Tables.ext_data
  · exact show ∀ V, a.val.closed V ↔ D.tables.closed (V.map e) by
      simpa only [Finset.map_eq_image] using! h.2.1
  · exact show ∀ S T, a.val.Thin S T ↔ D.tables.Thin (S.map e) (T.map e) by
      simpa only [Finset.map_eq_image] using! h.2.2.1
  · exact show ∀ B x, x ∈ B → a.val.row B x = D.tables.row (B.map e) (e x) by
      simpa only [Finset.map_eq_image] using! h.2.2.2

theorem embeds_of_labels {A : Chart (Fin n) ξ} (h : A.base.Fits D.base f)
    (labels : ∀ i, A.label i = D.label (f i)) : A.Embeds D ⟨f,h.1⟩ :=
  ⟨fun S => by rw [Finset.map_eq_image]; exact h.2.1 S,
    fun S T => by rw [Finset.map_eq_image,Finset.map_eq_image]; exact h.2.2.1 S T,
    fun S x hx => by rw [Finset.map_eq_image]; exact h.2.2.2 S x hx,labels⟩

end BaseChart.Fits
end VCSimpler
