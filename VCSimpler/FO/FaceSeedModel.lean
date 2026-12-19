module

public import VCSimpler.FO.FaceSeedData
import VCSimpler.FO.AuxiliaryMixed

/-! # Interpreting the path in the relational language of S

Read each symbol on its own tuple of the prescribed arity. At positive
levels the table and map symbols use exactly the same listings as the
finite diagram tests. Each selector in this initial structure is total
on the edges at its source level.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Prefix
open scoped Classical
noncomputable section

variable {G X : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} (L : Levels F e) {n : ℕ}

open UnsignedCode.ForRule (pack levelArity arity)

def levelRel (n : ℕ) [NeZero n] :
    (s : UnsignedCode.Level) → (Fin (levelArity .factorial n s) → Base G) → Prop
  | .constant, v => v (0 : Fin 1) = th G n
  | .nodes, v => v (0 : Fin 1) = .path (n-1)
  | .marked, v => v (0 : Fin 1) = .path (n-1)
  | .vertices, v => ∃ a, v (0 : Fin 1) = put G n a
  | .similarity, _ => False
  | .weight, v => ∃ a b, v (0 : Fin 3) = put G n a ∧ v (1 : Fin 3) = put G n b ∧ a ≠ b ∧
      v (2 : Fin 3) = th G (Prefix.pair L.cost e n a b)
  | .table, v => ∃ (b : Family n (width n) (Vert G n)) (i j : ℕ),
      v = pack .factorial (fun r => put G n ∘ b r) (th G i) (th G j) ∧
      L.Entry n (fun r => univ.image (b r)) i j

def baseRel : (n : ℕ) → (s : UnsignedCode.stock n) →
    (Fin (arity .factorial n s) → Base G) → Prop
  | 0, .order, v => ∃ q, v (0 : Fin 1) = .ord q
  | 0, .lt, v => ∃ a b, v (0 : Fin 2) = .ord a ∧ v (1 : Fin 2) = .ord b ∧ a < b
  | 0, .initial, v => v (0 : Fin 1) = th G 0
  | 1, s, v => L.levelRel 1 s v
  | i+2, .inl s, v => L.levelRel (i+2) s v
  | i+2, .inr .parent, v => v (0 : Fin 2) = .path (i+1) ∧ v (1 : Fin 2) = .path i
  | i+2, .inr .transport, v =>
      ∃ (b : Fin (width (i+1)) → Vert G (i+1)) (c : Fin (width (i+2)) → Vert G (i+2)),
        v = transferPack (i+1) (.path (i+1)) (put G (i+1) ∘ b) (put G (i+2) ∘ c) ∧
          L.Link (i+1) (univ.image b) (univ.image c)

@[instance_reducible] def seed : lang.Structure (Base G) where
  RelMap {_} r v := L.baseRel r.val.1 r.val.2 (v ∘ Fin.cast r.property)

omit [DecidableEq G] in
private theorem pack_eq {a b : Family n (width n) (Base G)} {i j u v : Base G}
    (eq : pack .factorial a i j = pack .factorial b u v) :
    a = b ∧ i = u ∧ j = v := by
  refine ⟨?_,?_,?_⟩
  · funext x y
    simpa only [pack,RowTyping.pos,Function.uncurry,Fin.append_left,Equiv.symm_apply_apply]
      using congrFun eq (RowTyping.pos n x y)
  · simpa [pack,RowTyping.out] using congrFun eq (RowTyping.out n 0)
  · simpa [pack,RowTyping.out] using congrFun eq (RowTyping.out n 1)

theorem placed : letI := L.seed; L.Placed := by
  let _ := L.seed
  constructor
  · intro x; rfl
  · intro i x; cases i <;> rfl
  · rintro (_|(_|i)) _ x
    · exact (NeZero.ne 0 rfl).elim
    all_goals rfl
  · rintro (_|(_|i)) x <;> rfl
  · intro x y; rfl
  · intro i x y; rfl
  · intro i x y u; cases i <;> exact id
  · intro i x; cases i <;> rfl
  · rintro (_|(_|i)) _ x y u
    · exact (NeZero.ne 0 rfl).elim
    all_goals rfl
  · intro n nz a u v
    have row : Row n a u v ↔ ∃ (b : Family n (width n) (Vert G n)) (i j : ℕ),
        pack .factorial a u v = pack .factorial (fun r => put G n ∘ b r) (th G i) (th G j) ∧
        L.Entry n (fun r => univ.image (b r)) i j := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ m => cases m <;> rfl
    rw [row]
    constructor
    · rintro ⟨b,i,j,eq,H⟩
      obtain ⟨A,B,C⟩ := pack_eq eq
      exact ⟨b,i,j,A,B,C,H⟩
    · rintro ⟨b,i,j,rfl,rfl,rfl,H⟩
      exact ⟨b,i,j,rfl,H⟩
  · intro n nz z a y
    have move : Auxiliary.transfer n z a y ↔
        ∃ (b : Fin (width n) → Vert G n) (c : Fin (width (n+1)) → Vert G (n+1)),
          transferPack n z a y = transferPack n (.path n) (put G n ∘ b) (put G (n+1) ∘ c) ∧
          L.Link n (univ.image b) (univ.image c) := by
      cases n
      · exact (NeZero.ne 0 rfl).elim
      · rfl
    rw [move]
    constructor
    · rintro ⟨b,c,eq,H⟩
      obtain ⟨A,B,C⟩ := Construction.FromSide.unpack eq
      exact ⟨b,c,A,B,C,H⟩
    · rintro ⟨b,c,rfl,rfl,rfl,H⟩
      exact ⟨b,c,rfl,H⟩

end
end VCSimpler.FO.FacePool.Levels
