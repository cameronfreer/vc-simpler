module

public import VCSimpler.FO.System
public import VCSimpler.FO.Matches
public import VCSimpler.Factor
public import VCSimpler.Descent

/-! # Receiving levels of systems of admitted blocks

On a fixed system only the point labels change. An embedding of the
root can use any of the coordinates of a requested extension. -/

@[expose] public section

namespace VCSimpler.FO.Intrinsic.System

open Chart

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {M : System X} {N : System Y}
  {ξ η : Ordinal.{0}} {l : X → Stamp} {n m : ℕ}

def Displays (M : System X) (l : X → Stamp) (d : Block n ξ) (f : Fin n ↪ X) :=
  M.names (zero d) f ∧ ∀ x, l (f x) = d.label x

structure Legal (M : System X) (ξ : Ordinal.{0}) (l : X → Stamp) : Prop where
  visible (x : X) : (l x).project ξ = l x
  law {n : ℕ} {a : Block n 0} {f : Fin n ↪ X} : M.names a f → ∀ β, β < ξ →
    a.tables.Lawful (startingMask (l ∘ f) β) (fun i => (l (f i)).offset β)

structure Receiver (M : System X) (ξ : Ordinal.{0}) (l : X → Stamp)  : Prop extends M.Legal ξ l where
  receive {n m : ℕ} {a : Block n ξ} {d : Block m ξ} {f : Fin n ↪ X} {i : Fin n ↪ Fin m} :
    M.Displays l a f → Admitted m (zero d) → a.Embeds d i → d.Fixed i →
    ∃ g, M.Displays l d g ∧ i.trans g = f

theorem zero_label (a : Block n 0) (i) : a.label i = none := by
  rw [← a.visible i]
  cases a.label i <;> simp [Stamp.project]

theorem zero_self (a : Block n 0) : zero a = a := ext_tables_label rfl (funext a.visible)

noncomputable def Legal.chart (h : M.Legal ξ l) {a : Block n 0} {f} (o : M.names a f) :
    Block n ξ := ⟨a.tables,a.legal,l ∘ f,fun _ => h.visible _,h.law o⟩

theorem Legal.base (h : M.Legal ξ l) {a : Block n 0} {f} (o : M.names a f) :
    zero (h.chart o) = a := by
  refine ext_tables_label rfl ?_
  funext i
  rw [zero_label,zero_label]

theorem Legal.shows (h : M.Legal ξ l) {a : Block n 0} {f} (o : M.names a f) :
    M.Displays l (h.chart o) f := ⟨by rw [h.base o]; exact o, fun _ => rfl⟩

theorem Displays.project {d : Block n ξ} {f} (o : M.Displays l d f) (le : η ≤ ξ) :
    M.Displays (fun x => (l x).project η) (d.project η le) f := by
  exact ⟨by rw [zero,Chart.project_project]; exact o.1,
    fun i => congrArg (Stamp.project η) (o.2 i)⟩

theorem emb_project {a : Block n ξ} {d : Block m ξ} {i}
    (h : a.Embeds d i) (le : η ≤ ξ) :
    (a.project η le).Embeds (d.project η le) i :=
  ⟨h.closed,h.order,h.row,fun x => congrArg (Stamp.project η) (h.label x)⟩

theorem Displays.restrict {a : Block n ξ} {d : Block m ξ} {i g}
    (o : M.Displays l d g) (h : a.Embeds d i) : M.Displays l a (i.trans g) :=
  ⟨M.restrict o.1 (emb_project h bot_le),fun x => (o.2 (i x)).trans (h.label x).symm⟩

theorem receiver_zero (M : System X) [Infinite X] : M.Receiver 0 (fun _ => none) := by
  refine ⟨⟨fun _ => rfl,fun _ _ h => (not_lt_of_ge bot_le h).elim⟩,?_⟩
  intro n m a d f i root ok h minimal
  obtain ⟨k,e,eq⟩ := enumerate_node i
  have front : i.trans e.symm.toEmbedding = Fin.castAddEmb k :=
    Function.Embedding.ext fun j => e.symm_apply_eq.mpr (eq j).symm
  have back := d.reindex_embeds e
  have fits := h.comp (back.inverse e)
  rw [front] at fits
  have fixed : (d.reindex e).Fixed (Fin.castAddEmb k) := by
    suffices h : d.Fixed ((Fin.castAddEmb k).trans e.toEmbedding) from
      (back.fixed_comp.mp h).2
    rw [show (Fin.castAddEmb k).trans e.toEmbedding = i from Function.Embedding.ext eq]
    exact minimal
  rw [zero_self] at ok
  have named := root.1
  rw [zero_self] at named
  obtain ⟨g,hg,r⟩ := M.receives named (hereditary ok back) fits fixed
  refine ⟨e.symm.toEmbedding.trans g,⟨?_,fun x => (zero_label d x).symm⟩,?_⟩
  · rw [zero_self]
    exact M.restrict hg (back.inverse e)
  · change (i.trans e.symm.toEmbedding).trans g = f
    rw [front,r]

theorem Legal.project (h : M.Legal ξ l) (le : η ≤ ξ) :
    M.Legal η (fun x => (l x).project η) := by
  refine ⟨fun _ => Stamp.project_project le_rfl _,?_⟩
  intro n a f o β lt
  exact ((h.chart o).project η le).blocks β lt

/-- Restore the upper labels of a root while keeping a given minimal lower extension. -/
theorem lift {a : Block n ξ} {d : Block m η} {i : Fin n ↪ Fin m} (le : η ≤ ξ)
    (h : (a.project η le).Embeds d i) (minimal : d.Fixed i) :
    ∃ e : Block m ξ, e.project η le = d ∧ a.Embeds e i ∧ e.Fixed i := by
  classical
  let s : Fin m → Stamp := Function.extend i a.label (fun _ => none)
  have left : s ∘ i = a.label := funext fun j => i.injective.extend_apply a.label (fun _ => none) j
  have cl := (h.closed _).mp a.tables.univ_closed
  let r : RootLabel d.tables (carrier i) ξ := {
    label := s
    visible := fun x => by
      by_cases hit : ∃ y, i y = x
      · obtain ⟨y,rfl⟩ := hit
        rw [show s (i y) = a.label y from congrFun left y,a.visible]
      · simp [s,hit,Stamp.project]
    blocks := fun β lt => by
      rw [carrier,← Chart.start_map s i β]
      apply (d.tables.lawful_pullback_iff i cl).mp
      rw [← h.tables_eq,left]
      exact (show a.tables.Lawful (startingMask a.label β) (fun j => ((s ∘ i) j).offset β)
        from left.symm ▸ a.blocks β lt) }
  obtain ⟨e,t,p,q,last,_⟩ := RootLabel.extend_all d cl minimal le r (by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    exact (congrArg (Stamp.project η) (congrFun left j)).trans (h.label j))
  refine ⟨e,ext_tables_label t (funext p),⟨fun S => ?_,fun S T => ?_,fun S x hx => ?_,?_⟩,last⟩
  · rw [t]; exact h.closed S
  · rw [t]; exact h.order S T
  · rw [t]; exact h.row S x hx
  · intro x
    exact (congrFun left x).symm.trans (q _ (Finset.mem_map_of_mem i (Finset.mem_univ x))).symm

theorem Receiver.project (h : M.Receiver ξ l) (le : η ≤ ξ) :
    M.Receiver η (fun x => (l x).project η) := by
  refine ⟨h.toLegal.project le,?_⟩
  intro n m a d f i o ok fits minimal
  let b := h.chart o.1
  have eq : b.project η le = a := ext_tables_label rfl (funext o.2)
  obtain ⟨e,rfl,u,v⟩ := lift le (a := b) (i := i) (d := d) (eq.symm ▸ fits) minimal
  rw [zero,Chart.project_project] at ok
  obtain ⟨g,t,r⟩ := h.receive (h.shows o.1) ok u v
  exact ⟨g,t.project le,r⟩

/-- A match at the successor extends across the whole requested block at the preceding stage. -/
theorem Receiver.oneMove {v : Y → Stamp} (t : N.Receiver (Order.succ ξ) v)
    {a : Block n (Order.succ ξ)} {d : Block m (Order.succ ξ)} {i f g}
    (root : N.Displays v a f) (fits : a.Embeds d i) (source : M.Displays l d g) :
    ∃ u, N.Displays (fun y => (v y).project ξ) (d.project ξ (Order.le_succ ξ)) u ∧
      i.trans u = f := by
  obtain ⟨e,p,s,h⟩ := FO.one_move d ((fits.closed _).mp a.tables.univ_closed)
  have base : zero e = zero d := by
    exact ext_tables_label (congrArg (fun b : Block m ξ => b.tables) p)
      (funext fun x => (zero_label _ x).trans (zero_label _ x).symm)
  have ht : e.tables = d.tables := congrArg (fun b : Block m ξ => b.tables) p
  have he : a.Embeds e i := by
    refine ⟨fun S => ?_,fun S T => ?_,fun S x hx => ?_,fun x =>
      (fits.label x).trans (s _ (Finset.mem_map_of_mem _ (Finset.mem_univ x))).symm⟩
    · rw [ht]; exact fits.closed S
    · rw [ht]; exact fits.order S T
    · rw [ht]; exact fits.row S x hx
  obtain ⟨u,o,r⟩ := t.receive root (base.symm ▸ M.admitted source.1) he h
  exact ⟨u,p ▸ o.project (Order.le_succ ξ),r⟩

/-- At a limit the same copy received past the last stamp of a request
works throughout the tail of a coherent tower. -/
theorem receiver_limit {δ : Ordinal.{0}} (hd : Order.IsSuccLimit δ)
    (tower : Set.Iio δ → X → Stamp) (recv : ∀ j : Set.Iio δ, M.Receiver j (tower j))
    (coh : ∀ i j : Set.Iio δ, i ≤ j → ∀ x, (tower j x).project i = tower i x) :
    ∃ l, M.Receiver δ l ∧ ∀ i : Set.Iio δ, ∀ x, (l x).project i = tower i x := by
  let l (x : X) := Stamp.atLimit (fun j => tower j x)
  have hp (i : Set.Iio δ) (x : X) : (l x).project i = tower i x :=
    Stamp.atLimit_project _ (fun a b h => coh a b h x) i
  have law : M.Legal δ l := by
    refine ⟨fun x => Stamp.atLimit_visible _ (fun a b h => coh a b h x),?_⟩
    intro n a f o β hb
    let j : Set.Iio δ := ⟨Order.succ β,hd.succ_lt hb⟩
    have lt : β < j.val := Order.lt_succ β
    have masks : startingMask (tower j ∘ f) β = startingMask (l ∘ f) β := by
      ext i
      simp only [mem_startingMask,Function.comp_apply,← hp,Stamp.present_project lt]
    simpa only [masks,← hp,Stamp.offset_project lt] using (recv j).law o β lt
  refine ⟨l,⟨law,?_⟩,hp⟩
  intro n m a d f i root ok fits fixed
  obtain ⟨j,early⟩ := Stamp.finite_visible hd d.label d.visible
  have p : j.val ≤ δ := le_of_lt j.property
  have visible : (d.project j p).label = d.label := funext early
  have min : (d.project j p).Fixed i := by unfold Fixed; rw [visible]; exact fixed
  have pr := root.project p
  rw [show (fun x => (l x).project j) = tower j from funext (hp j)] at pr
  obtain ⟨g,showing,r⟩ := (recv j).receive pr
    (by rw [zero,Chart.project_project]; exact ok) (emb_project fits p) min
  have names := showing.1
  rw [zero,Chart.project_project] at names
  let u := law.chart names
  have eq (x) : (u.label x).project j = d.label x :=
    (hp j (g x)).trans ((showing.2 x).trans (early x))
  have start : startingMask u.label j = finalTop d.label := by
    rw [← u.top_after_projection p]
    exact congrArg finalTop (funext eq)
  have shrink : d.tables.Thin (finalTop u.label) (finalTop d.label) :=
    start ▸ u.final_thin_start j.property
  have same := fixed _ shrink (by
    ext x
    simp only [Finset.mem_inter,mem_finalTop,and_congr_left_iff]
    intro hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    have hy : g (i y) = f y := DFunLike.congr_fun r y
    change l (g (i y)) = none ↔ _
    rw [hy,root.2,fits.label])
  refine ⟨g,⟨names,fun x => ?_⟩,r⟩
  change u.label x = d.label x
  cases he : d.label x with
  | none => exact mem_finalTop.mp (same.symm ▸ mem_finalTop.mpr he)
  | some w => exact Stamp.eq_of_project_some ((eq x).trans he)

end VCSimpler.FO.Intrinsic.System
