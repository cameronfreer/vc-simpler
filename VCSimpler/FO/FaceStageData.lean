module

public import VCSimpler.FO.FaceStageReserve
public import VCSimpler.FO.FaceStepFull
public import VCSimpler.FO.FaceRouteLimit
import Mathlib.Order.Zorn

/-! # Stages for realizing S5 without increasing the order

Use one copy of the original carrier for the seed and one for witness
slots. Stages are ordered by embeddings preserving these addresses,
birth ordinals and the finite requests at which points were added.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight
open FirstOrder FirstOrder.Language FacePool.Levels
open scoped Classical
noncomputable section

variable {A : Type} [lang.Structure A] {p : ℕ → A} {slot : Job (A ⊕ A) ↪ A}

structure Tower (p : ℕ → A) (slot : Job (A ⊕ A) ↪ A) where
  M : Type
  [str : lang.Structure M]
  [dec : DecidableEq M]
  addr : M ↪ (A ⊕ A)
  seed : A ↪[lang] M
  fixed : ∀ a, addr (seed a) = Sum.inl a
  ord : OrderLaws M
  orders : ∀ x : M, InOrder x → x ∈ Set.range seed
  laws : ∀ h, FiniteLaws h M MapBlockLaws
  birth : ∀ n [NeZero n], Births n (seed (p n)) (Set.range seed)
  d : M → Ordinal.{0}
  down : Descends (seed ∘ p) (Set.range seed) d
  used : Reserved slot addr

attribute [instance] Tower.str Tower.dec

namespace Tower

def req (T : Tower p slot) (n : ℕ) := (T.birth (n+1)).request

instance : LE (Tower p slot) where
  le S T := ∃ f : S.M ↪[lang] T.M, (∀ x, T.addr (f x) = S.addr x) ∧
    (∀ x, T.d (f x) = S.d x) ∧ ∀ n x, T.req n (f x) = f '' S.req n x

instance : Preorder (Tower p slot) where
  le_refl S := ⟨FirstOrder.Language.Embedding.refl lang _,fun _ => rfl,
    fun _ => rfl,fun n x => (Set.image_id (S.req n x)).symm⟩
  le_trans := by
    rintro S T U ⟨f,hf,bf,rf⟩ ⟨g,hg,bg,rg⟩
    refine ⟨g.comp f,fun x => (hg _).trans (hf x),fun x => (bg _).trans (bf x),?_⟩
    intro n x
    change U.req n (g (f x)) = (g ∘ f) '' S.req n x
    rw [rg,rf,Set.image_image]
    rfl

def start (p : ℕ → A) (slot : Job (A ⊕ A) ↪ A) (o : OrderLaws A)
    (l : ∀ h, FiniteLaws h A MapBlockLaws)
    (b : ∀ n [NeZero n], Births n (p n) Set.univ) : Tower p slot where
  M := A
  addr := Function.Embedding.inl
  seed := FirstOrder.Language.Embedding.refl lang _
  fixed _ := rfl
  ord := o
  orders x _ := ⟨x,rfl⟩
  laws := l
  birth := by
    change ∀ n [NeZero n], Births n (p n) (Set.range (id : A → A))
    rw [Set.range_id]
    exact b
  d _ := 0
  down _ _ _ _ out := (out (fun x _ => ⟨x,rfl⟩)).elim
  used _ _ eq := by cases eq

end Tower
end
end VCSimpler.FO.Auxiliary.FaceWeight
