module

public import VCSimpler.FO.AuxiliaryEffectiveAxiomsBase

/-! # Codes for packed table and transfer atoms -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti
open EffectiveSearch

open UnsignedCode.ForRule (tableSymbol)

/-! All level arguments `i` in the numerical operations below refer to
mathematical level `i+1`. The context size `k` counts bound variables. -/

variable {α : Type} [Primcodable α] {k i : ℕ}

/-- A table atom receives the vertex slots one list per edge, followed by
the two output slots. -/
def tableAtomCode (k i : ℕ) (rows : List (List ℕ)) (u v : ℕ) : ℕ :=
  relCode k (symbolCode (levelSymbol .table i), rows.flatten ++ [u,v])

theorem primrec_tableAtomCode {n j u v : α → ℕ} {rows : α → List (List ℕ)}
    (hn : Primrec n) (hj : Primrec j) (hr : Primrec rows) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun x => tableAtomCode (n x) (j x) (rows x) (u x) (v x) :=
  primrec_relCode.comp hn (Primrec.pair ((primrec_levelSymbol .table).comp hj)
    (list_append.comp (list_flatten.comp hr) (list_cons.comp hu (list_cons.comp hv (const [])))))

/-- A transfer atom receives the child slot, the source edge, then the target edge. -/
def transferAtomCode (k i z : ℕ) (src dst : List ℕ) : ℕ :=
  relCode k (symbolCode ⟨_,transferSymbol (i+1)⟩, z :: (src ++ dst))

theorem primrec_transferSymbol :
    Primrec fun j : ℕ => symbolCode ⟨_,transferSymbol (j+1)⟩ :=
  primrec_stockSymbol (.inr .transport)

theorem primrec_transferAtomCode {n j z : α → ℕ} {src dst : α → List ℕ}
    (hn : Primrec n) (hj : Primrec j) (hz : Primrec z) (hs : Primrec src) (hd : Primrec dst) :
    Primrec fun x => transferAtomCode (n x) (j x) (z x) (src x) (dst x) :=
  primrec_relCode.comp hn (Primrec.pair (primrec_transferSymbol.comp hj)
    (list_cons.comp hz (list_append.comp hs hd)))

def rowSlots {m n : ℕ} (a : Fin m → Fin n → Fin k) : List (List ℕ) :=
  List.ofFn fun r => List.ofFn (Fin.val ∘ a r)

/-- Compute slot lists by evaluating a numeric address on an explicit grid. -/
def slotGrid (m n : ℕ) (f : ℕ × ℕ → ℕ) : List (List ℕ) :=
  (List.range m).map fun r => (List.range n).map fun s => f (r,s)

theorem primrec_slotGrid {m n : α → ℕ} {f : α → ℕ × ℕ → ℕ}
    (hm : Primrec m) (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun x => slotGrid (m x) (n x) (f x) :=
  list_map (list_range.comp hm) (to₂ (list_map (list_range.comp (hn.comp fst))
    (to₂ (hf.comp (fst.comp fst) (Primrec.pair (snd.comp fst) snd)))))

theorem slotGrid_eq {m n : ℕ} (a : Fin m → Fin n → Fin k) (f : ℕ × ℕ → ℕ)
    (h : ∀ (r : Fin m) (s : Fin n), f (r.val,s.val) = (a r s).val) : slotGrid m n f = rowSlots a := by
  unfold slotGrid rowSlots
  apply List.ext_getElem
  · simp
  intro r hr hr'
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem
  · simp
  intro s hs hs'
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
  exact h ⟨r, by simpa using hr⟩ ⟨s, by simpa using hs⟩

/-- The vertex slots are packed in row-major order. -/
theorem table_slots (a : Fin (i+1) → Fin (width (i+1)) → Fin k) (u v : Fin k) :
    List.ofFn (Fin.val ∘ UnsignedCode.ForRule.pack .factorial a u v) =
      (rowSlots a).flatten ++ [u.val,v.val] := by
  rw [← List.map_ofFn, UnsignedCode.ForRule.pack, List.ofFn_fin_append, List.map_append,
    List.map_ofFn, List.ofFn_mul]
  refine congrArg₂ (· ++ ·) (congrArg List.flatten ?_) rfl
  refine congrArg List.ofFn (funext fun r => congrArg List.ofFn (funext fun s => ?_))
  have h (t : Fin ((i+1) * width (i+1))) (ht : t.val = r.val * width (i+1) + s.val) :
      finProdFinEquiv.symm t = (r,s) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change t.val = s.val + width (i+1) * r.val
    rw [ht, Nat.mul_comm, Nat.add_comm]
  simp only [Function.comp_apply, Function.uncurry]
  rw [h]
  rfl

theorem code_tableAtom (a : Fin (i+1) → Fin (width (i+1)) → Fin k) (u v : Fin k) :
    (RowTyping.atom (i+1) a u v).code =
      tableAtomCode k i (rowSlots a) u v := by
  have eq : levelSymbol .table i = ⟨_,tableSymbol .factorial (i+1)⟩ := by
    cases i <;> rfl
  unfold tableAtomCode
  rw [eq, ← table_slots a u v]
  exact code_rel _ _

theorem codes_tableAtom (a : Fin (i+1) → Fin (width (i+1)) → Fin k) (u v : Fin k) :
    Codes k (tableAtomCode k i (rowSlots a) u v)
      (fun _ _ w => Row (i+1) (fun r => w ∘ a r) (w u) (w v)) :=
  ⟨RowTyping.atom (i+1) a u v,(BoundedFormula.IsAtomic.rel _ _).isQF,
    code_tableAtom a u v, fun _ _ w => RowTyping.realize_atom a u v default w⟩

theorem transfer_slots (z : Fin k) (a : Fin (width (i+1)) → Fin k)
    (b : Fin (width (i+2)) → Fin k) :
    List.ofFn (Fin.val ∘ transferPack (i+1) z a b) =
      z.val :: (List.ofFn (Fin.val ∘ a) ++ List.ofFn (Fin.val ∘ b)) := by
  rw [← List.map_ofFn, transferPack, List.ofFn_fin_append, List.ofFn_fin_append,
    List.map_append, List.map_append, List.map_ofFn, List.map_ofFn, List.map_ofFn]
  rfl

theorem codes_transferAtom (z : Fin k) (a : Fin (width (i+1)) → Fin k)
    (b : Fin (width (i+2)) → Fin k) :
    Codes k (transferAtomCode k i z (List.ofFn (Fin.val ∘ a)) (List.ofFn (Fin.val ∘ b)))
      (fun _ _ w => transfer (i+1) (w z) (w ∘ a) (w ∘ b)) := by
  unfold transferAtomCode
  rw [← transfer_slots z a b]
  exact (codes_rel (transferSymbol (i+1)) (transferPack (i+1) z a b)).congr
    fun _ _ w => MapClause.realize_atom (i+1) w z a b

end VCSimpler.FO.Auxiliary.EffectiveDiagram
