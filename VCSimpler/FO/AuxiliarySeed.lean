module

public import VCSimpler.FO.AuxiliaryUnmarked
import VCSimpler.FO.UnsignedAdmission

/-! # Starting diagrams consisting of thresholds and a single node chain -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction.Seed

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure UnsignedCode

variable {h : ℕ}

abbrev Space (h : ℕ) := Fin (h+1) ⊕ Fin h

def kind : Space h → SortTag
  | .inl _ => .order
  | .inr i => .nodes i

def value (n : ℕ) (x : Space h) := ∃ a : Fin (h+1), x = .inl a ∧ a.val = n

def lt (x y : Space h) := ∃ a b : Fin (h+1), x = .inl a ∧ y = .inl b ∧ a < b

def level (i : ℕ) (x : Space h) := ∃ a : Fin h, x = .inr a ∧ a.val = i

def rel : (k : ℕ) → lang.Relations k → (Fin k → Space h) → Prop
  | 1, r, v => r = (kind (v 0)).symbol ∨ ∃ n, r = thresholdSymbol n ∧ value n (v 0)
  | 2, r, v => (r = ltSymbol ∧ lt (v 0) (v 1)) ∨
      ∃ i, r = parentSymbol i ∧ level (i+1) (v 0) ∧ level i (v 1)
  | _, _, _ => False

@[instance_reducible] def model (h : ℕ) : lang.Structure (Space h) where
  RelMap := @rel h

local instance : lang.Structure (Space h) := model h

theorem sort_inj : Function.Injective SortTag.symbol := by
  intro s t e
  cases s with
  | order =>
    cases t with
    | order => rfl
    | nodes j | vertices j => cases j <;> cases e
  | nodes i | vertices i =>
    cases t with
    | order => cases i <;> cases e
    | nodes j | vertices j => cases i <;> cases j <;> cases e <;> rfl

theorem sort_ne (s : SortTag) (n : ℕ) : s.symbol ≠ thresholdSymbol n := by
  cases s with
  | order => match n with | 0 | 1 | _+2 => intro e; cases e
  | nodes i | vertices i =>
    cases i <;> (match n with | 0 | 1 | _+2 => intro e; cases e)

theorem sort (s : SortTag) (x : Space h) : InSort s x ↔ s = kind x :=
  ⟨fun b => b.elim (fun e => sort_inj e) (fun ⟨_,e,_⟩ => (sort_ne _ _ e).elim),
    fun e => .inl (congrArg SortTag.symbol e)⟩

theorem th (n : ℕ) (x : Space h) : Threshold n x ↔ value n x := by
  have eq (k : ℕ) : (thresholdSymbol k).val.1 = k := by match k with | 0 | 1 | _+2 => rfl
  refine ⟨?_,fun a => .inr ⟨n,rfl,a⟩⟩
  rintro (e|⟨i,e,a⟩)
  · exact (sort_ne _ _ e.symm).elim
  obtain rfl : n = i := (eq n).symm.trans ((congrArg (fun r : lang.Relations 1 =>
    r.val.1) e).trans (eq i))
  exact a

theorem ord (x : Space h) : InOrder x ↔ ∃ i, x = Sum.inl i := by
  rw [InOrder,sort]
  cases x <;> simp [kind]

theorem node (i : ℕ) (x : Space h) : Node i x ↔ level i x := by
  rw [Node,sort]
  cases x <;> simp [kind,level,eq_comm]

theorem no_vertex (i : ℕ) (x : Space h) : ¬ Vertex i x := by
  rw [Vertex,sort]
  cases x <;> simp [kind]

theorem less (x y : Space h) : Below x y ↔ lt x y := by
  refine ⟨?_,fun b => .inl ⟨rfl,b⟩⟩
  rintro (⟨_,b⟩|⟨_,e,_⟩)
  · exact b
  · cases e

theorem parent (i : ℕ) (x y : Space h) :
    Parent i x y ↔ level (i+1) x ∧ level i y := by
  refine ⟨?_,fun b => .inr ⟨i,rfl,b⟩⟩
  rintro (⟨e,_⟩|⟨j,e,b⟩)
  · cases e
  obtain rfl : i = j := Nat.add_right_cancel
    (show i+2 = j+2 from congrArg (fun r : lang.Relations 2 => r.val.1) e)
  exact b

theorem order (h : ℕ) : FiniteOrderLaws h (Space h) := by
  constructor
  · intro s t ne x a b
    exact ne (((sort _ _).mp a).trans ((sort _ _).mp b).symm)
  · simp only [less,lt,ord]
    rintro _ _ ⟨i,j,rfl,rfl,_⟩
    exact ⟨⟨i,rfl⟩,j,rfl⟩
  · simp only [less,lt]
    rintro _ ⟨i,j,rfl,e,lt⟩
    exact lt.ne (Sum.inl.inj e)
  · simp only [less,lt]
    rintro _ _ _ ⟨i,j,rfl,rfl,a⟩ ⟨k,l,e,rfl,b⟩
    obtain rfl := Sum.inl.inj e
    exact ⟨i,l,rfl,rfl,a.trans b⟩
  · simp only [ord,less,lt]
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    rcases lt_trichotomy i j with a|rfl|a
    · exact .inr (.inl ⟨i,j,rfl,rfl,a⟩)
    · exact .inl rfl
    · exact .inr (.inr ⟨j,i,rfl,rfl,a⟩)
  · simp only [th,value,ord]
    rintro _ _ ⟨i,rfl,_⟩
    exact ⟨i,rfl⟩
  · intro n le
    let i : Fin (h+1) := ⟨n,by omega⟩
    refine ⟨.inl i,(th _ _).mpr ⟨i,rfl,rfl⟩,?_⟩
    intro x hx
    obtain ⟨j,rfl,e⟩ := (th _ _).mp hx
    exact congrArg Sum.inl (Fin.ext e)
  · simp only [th,value,less,lt]
    rintro n _ _ _ ⟨i,rfl,hi⟩ ⟨j,rfl,hj⟩
    exact ⟨i,j,rfl,rfl,Fin.mk_lt_mk.mpr (by omega)⟩

theorem unique {i} {x y : Space h} (a : level i x) (b : level i y) : x = y := by
  obtain ⟨u,rfl,e⟩ := a
  obtain ⟨v,rfl,f⟩ := b
  exact congrArg Sum.inr (Fin.ext (e.trans f.symm))

theorem nodes (h : ℕ) : NodeLaws (Space h) := by
  constructor
  · simp only [parent,node]
    exact fun _ _ _ => id
  · intro i x hx
    obtain ⟨u,rfl,e⟩ := (node _ _).mp hx
    let v : Fin h := ⟨i,by omega⟩
    refine ⟨.inr v,(parent _ _ _).mpr ⟨⟨u,rfl,e⟩,v,rfl,rfl⟩,?_⟩
    exact fun y hy => unique ((parent _ _ _).mp hy).2 ⟨v,rfl,rfl⟩
  · exact fun _ _ _ _ t => False.elim t
  · exact fun _ _ _ a b ne => (ne (unique ((node _ _).mp a) ((node _ _).mp b))).elim
  · exact fun _ _ _ _ t => False.elim t
  · exact fun _ _ _ _ _ t => False.elim t
  · exact fun _ _ _ _ _ _ _ t => False.elim t
  · exact fun _ _ _ _ _ _ _ _ _ t => False.elim t

theorem large {k : ℕ} (r : lang.Relations k) (v : Fin k → Space h) (hk : 2 < k) :
    ¬ RelMap r v := by
  match k with
  | 0 | 1 | 2 => omega
  | _+3 => exact id

theorem no_row (n : ℕ) [NeZero n] (a : Fin n → Fin (width n) → Space h) (u v : Space h) :
    ¬ Row n a u v := by
  apply large
  change 2 < n * width n + 2
  have p : 0 < n * width n :=
    Nat.mul_pos (NeZero.pos _) (Nat.mul_pos (NeZero.pos _) (Nat.factorial_pos _))
  omega

theorem no_map (n : ℕ) [NeZero n] (z : Space h) (a y) :
    ¬ transfer n z a y := by
  apply large
  have p : 0 < width n := Nat.mul_pos (NeZero.pos _) (Nat.factorial_pos _)
  have q : 0 < width (n+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  omega

theorem laws (h : ℕ) : FiniteLaws h (Space h) MapBlockLaws := by
  refine ⟨order h,nodes h,?_,fun n _ a u v t => (no_row n a u v t).elim,?_,?_,?_,?_⟩
  · constructor
    · exact fun n x _ hx => (no_vertex n x hx).elim
    · exact fun _ _ _ _ t => False.elim t
    · exact fun _ _ _ _ t => False.elim t
    · exact fun _ _ _ _ _ t => False.elim t
    · exact fun _ _ _ _ t => False.elim t
  · intro n m nz _ x t _ _
    refine ⟨0,Nat.zero_le _,baseData 0,admissible_empty,Fin.elim0,fun i => i.elim0,
      fun i => i.elim0,?_,?_,?_⟩
    · intro B
      exact ⟨fun _ => ⟨∅,by ext i; exact i.elim0⟩,fun _ => trivial⟩
    · intro B _
      obtain rfl : B = ∅ := by ext i; exact i.elim0
      simp
    · exact fun _ _ _ => ⟨fun p => (no_row _ _ _ _ p).elim, fun ⟨b,_⟩ => (b 0).elim0⟩
  · intro n nz _
    exact ⟨fun z a y t => (no_map _ z a y t).elim, fun z a y t => (no_map _ z a y t).elim,
      fun z a y _ t => (no_map _ z a y t).elim, fun _ _ _ t => (no_row n _ _ _ t.2.2).elim⟩
  · exact fun _ _ _ _ _ _ _ _ a => (no_map _ _ _ _ a.1).elim
  · exact fun _ _ _ _ _ _ _ _ _ _ a => (no_map _ _ _ _ (a 0).1).elim

theorem good (h : ℕ) : Good h (Space h) := by
  refine ⟨laws h, ?_, ?_⟩
  · rintro (x|x)
    · exact .inl ((ord _).mpr ⟨_,rfl⟩)
    · exact .inr (.inl ⟨x.val,x.isLt,(node _ _).mpr ⟨x,rfl,rfl⟩⟩)
  · intro k r v hv
    change rel k r v at hv
    match k with
    | 0 | _+3 => exact False.elim hv
    | 1 =>
      rcases hv with rfl|⟨n,rfl,i,_,e⟩
      · rw [mem_unmarkedSymbols]
        cases v 0 with
        | inl a => exact ⟨Nat.zero_le _,trivial⟩
        | inr a =>
          change ((SortTag.nodes a.val).symbol).val.1 ≤ h ∧ _
          obtain ⟨j,hj⟩ := a
          cases j <;> exact ⟨hj,by intro e; cases e⟩
      exact (thresholdSymbol_mem_iff h n).mpr (by omega)
    | 2 =>
      rcases hv with ⟨rfl,_⟩|⟨i,rfl,⟨a,_,e⟩,_⟩
      · exact (mem_unmarkedSymbols _ _).mpr ⟨Nat.zero_le _,trivial⟩
      exact (mem_unmarkedSymbols _ _).mpr ⟨show i+2 ≤ h by omega,by intro q; cases q⟩

def stage (h : ℕ) : Stage h where
  A := Space h
  good := good h
  populated i hi := ⟨.inr ⟨i,hi⟩,(node _ _).mpr ⟨_,rfl,rfl⟩⟩

end VCSimpler.FO.Auxiliary.Construction.Seed
