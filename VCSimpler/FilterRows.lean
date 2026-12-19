module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.Lattice

/-! # Amalgamating rows of allowed configurations

Adjoin one common formal top with unrestricted row. Each finite
meet-closed side has a ceiling. Its value on a pure point of the
opposite side belongs to the overlap by interpolation.
-/

@[expose] public section

namespace VCSimpler.Hidden

open Set

variable {X : Type*} [SemilatticeInf X] [OrderTop X]

structure Side (X : Type*) [SemilatticeInf X] [OrderTop X] where
  pts : Set X
  fin : pts.Finite
  top : ⊤ ∈ pts
  meet : ∀ {x y}, x ∈ pts → y ∈ pts → x ⊓ y ∈ pts

namespace Side

variable (A B : Side X)

theorem exists_ceil (x : X) :
    ∃ y ∈ A.pts, x ≤ y ∧ ∀ z ∈ A.pts, x ≤ z → y ≤ z := by
  obtain ⟨y,⟨ay,xy⟩,least⟩ := (A.fin.inter_of_left (s := A.pts) (t := Ici x)).exists_minimal
    ⟨⊤,A.top,le_top⟩
  refine ⟨y,ay,xy,fun z az xz => ?_⟩
  exact (least (y := y ⊓ z) ⟨A.meet ay az,le_inf xy xz⟩ inf_le_left).trans inf_le_right

noncomputable def ceil (x : X) := (A.exists_ceil x).choose

theorem mem (x : X) : A.ceil x ∈ A.pts := (A.exists_ceil x).choose_spec.1
theorem above (x : X) : x ≤ A.ceil x := (A.exists_ceil x).choose_spec.2.1
theorem least {x z : X} (az : z ∈ A.pts) (h : x ≤ z) : A.ceil x ≤ z :=
  (A.exists_ceil x).choose_spec.2.2 z az h

theorem fixed {x} (h : x ∈ A.pts) : A.ceil x = x := le_antisymm (A.least h le_rfl) (A.above x)
theorem mono : Monotone A.ceil := fun _ y le => A.least (A.mem y) (le.trans (A.above y))

def Interpolates := ∀ x ∈ A.pts, ∀ y ∈ B.pts, x ≤ y →
  ∃ z ∈ A.pts ∩ B.pts, x ≤ z ∧ z ≤ y

theorem cross (h : A.Interpolates B) {x} (hx : x ∈ A.pts) : B.ceil x ∈ A.pts := by
  obtain ⟨z,⟨az,bz⟩,xz,zy⟩ := h x hx _ (B.mem x) (B.above x)
  exact (le_antisymm zy (B.least bz xz)) ▸ az

theorem commute (h : A.Interpolates B) (k : B.Interpolates A) (x : X) :
    A.ceil (B.ceil x) = B.ceil (A.ceil x) := by
  apply le_antisymm
  · exact A.least (A.cross B h (A.mem x)) (B.mono (A.above x))
  · exact B.least (B.cross A k (B.mem x)) (A.mono (B.above x))

end Side

variable {U V W T : Type*} (A B : Side X)
  (D : X → Set U) (E : X → Set V) (p : W → U) (q : W → V)

def Rows (A : Side X) (D : X → Set U) :=
  ∀ x ∈ A.pts, ∀ y ∈ A.pts, x ≤ y → D x ⊆ D y

def joint (x : X) : Set W := {w | p w ∈ D (A.ceil x) ∧ q w ∈ E (B.ceil x)}

theorem joint_mono (d : Rows A D) (e : Rows B E) : Monotone (joint A B D E p q) := by
  intro x y h w hw
  exact ⟨d _ (A.mem x) _ (A.mem y) (A.mono h) hw.1,
    e _ (B.mem x) _ (B.mem y) (B.mono h) hw.2⟩

/-- Every increasing assignment that respects the pure upper bounds lies
inside the joint row, even at a mixed point. -/
theorem greatest (H : X → Set W) (inc : Monotone H)
    (left : ∀ x ∈ A.pts, p '' H x ⊆ D x) (right : ∀ x ∈ B.pts, q '' H x ⊆ E x)
    (x : X) : H x ⊆ joint A B D E p q x := by
  intro w hw
  exact ⟨left _ (A.mem x) ⟨w,inc (A.above x) hw,rfl⟩,
    right _ (B.mem x) ⟨w,inc (B.above x) hw,rfl⟩⟩

/-- The induction input is amalgamation of individual configurations on
the later sorts. Interchanging the sides gives the other projection. -/
theorem exact_image (r : U → T) (s : V → T)
    (glue : ∀ u v, r u = s v → ∃ w, p w = u ∧ q w = v)
    (cross : A.Interpolates B) (inc : Rows A D)
    (trace : ∀ z ∈ A.pts ∩ B.pts, r '' D z = s '' E z)
    {x : X} (hx : x ∈ A.pts) : p '' joint A B D E p q x = D x := by
  ext u
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact A.fixed hx ▸ hw.1
  · intro hu
    have h := A.cross B cross hx
    have mem : r u ∈ r '' D (B.ceil x) := ⟨u,inc _ hx _ h (B.above x) hu,rfl⟩
    rw [trace _ ⟨h,B.mem x⟩] at mem
    obtain ⟨v,hv,e⟩ := mem
    obtain ⟨w,wp,wq⟩ := glue u v e.symm
    exact ⟨w,⟨by rwa [wp,A.fixed hx],by rwa [wq]⟩,wp⟩

end VCSimpler.Hidden
