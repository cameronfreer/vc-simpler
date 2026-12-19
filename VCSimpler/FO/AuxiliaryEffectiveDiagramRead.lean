module

public import VCSimpler.FO.AuxiliaryEffectiveDiagram

/-! # Correctness of the finite table enumeration -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec

variable {α β : Type} {n h : ℕ}

/-- The numbers assigned to the positions need not be consecutive.
In particular, positions for the root can use their full diagram numbers. -/
def key (e : α ↪ ℕ) (s : Relation) (a : Fin s.1 → α) : Atom :=
  (symbolCode s,List.ofFn (e ∘ a))

theorem key_mem (e : α ↪ ℕ) (bound : ∀ x, e x < n)
    (s : Relation) (hs : s ∈ unmarkedSymbols h) (a : Fin s.1 → α) :
    key e s a ∈ atoms h n := by
  rw [mem_atoms]
  refine ⟨(symbolCode_mem _ _).mpr hs,List.length_ofFn,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := (List.mem_ofFn' (e ∘ a) i).mp hi
  exact bound _

/-- The decoding uses the exact stock at height h. -/
noncomputable def read (e : α ↪ ℕ) (h : ℕ) (T : Table) : Diagram α where
  symbols := unmarkedSymbols h
  truth s a := holds T (key e s.val a)

theorem read_rel (e : α ↪ ℕ) {T : Table} (ht : T ∈ tables h n)
    {k : ℕ} (r : lang.Relations k) (a : Fin k → α) :
    (read e h T).model.RelMap r a ↔ holds T (key e ⟨k,r⟩ a) = true := by
  refine ⟨fun ⟨_,v⟩ => v,fun v => ⟨?_,v⟩⟩
  exact (symbolCode_mem _ _).mp (mem_atoms.mp (valid_atom ht ((holds_iff _ _).mp v))).1

theorem read_restrict (e : α ↪ ℕ) (j : β ↪ α) (h : ℕ) (T : Table) :
    (read e h T).restrict j = read (j.trans e) h T := rfl

/-- No two different atomic instances share a key. -/
theorem key_injective (e : α ↪ ℕ) :
    Function.Injective (fun p : Σ s : Relation, Fin s.1 → α => key e p.1 p.2) := by
  rintro ⟨s,a⟩ ⟨t,b⟩ eq
  have same : s = t := symbolCode_injective (congrArg Prod.fst eq)
  subst t
  have f : e ∘ a = e ∘ b := List.ofFn_injective (congrArg Prod.snd eq)
  have ab : a = b := funext fun i => e.injective (congrFun f i)
  rw [ab]

/-- Every truth assignment, including the empty assignment, occurs
among the uniformly computed tables. No decision procedure for the input
propositions is presumed in the surjectivity proof. -/
theorem exists_table (e : α ↪ ℕ) (bound : ∀ x, e x < n) (D : Diagram α)
    (hs : D.symbols = unmarkedSymbols h) :
    ∃ T ∈ tables h n, read e h T = D := by
  classical
  rcases D with ⟨S,d⟩
  change S = unmarkedSymbols h at hs
  subst S
  let yes (x : Atom) := ∃ (s : ↥(unmarkedSymbols h)) (a : Fin s.val.1 → α),
    key e s.val a = x ∧ d s a
  let T := (atoms h n).filter (fun x => decide (yes x))
  have eq : ∀ (s : ↥(unmarkedSymbols h)) (a : Fin s.val.1 → α),
      holds T (key e s.val a) = true ↔ d s a := by
    intro s a
    rw [holds_iff,List.mem_filter,decide_eq_true_eq,and_iff_right (key_mem e bound _ s.property a)]
    constructor
    · rintro ⟨t,b,k,hb⟩
      have p : (⟨t.val,b⟩ : Σ r : Relation, Fin r.1 → α) = ⟨s.val,a⟩ := key_injective e k
      obtain rfl : t = s := Subtype.ext (congrArg Sigma.fst p)
      have ba : b = a := eq_of_heq (Sigma.mk.inj p).2
      rwa [← ba]
    · exact fun ha => ⟨s,a,rfl,ha⟩
  refine ⟨T,List.mem_sublists'.mpr (List.filter_sublist),?_⟩
  exact congrArg (Diagram.mk (unmarkedSymbols h)) (funext fun s => funext fun a => propext (eq s a))

theorem range_read (e : α ↪ ℕ) (bound : ∀ x, e x < n) (D : Diagram α) :
    (∃ T ∈ tables h n, read e h T = D) ↔ D.symbols = unmarkedSymbols h :=
  ⟨by rintro ⟨_,_,rfl⟩; rfl,exists_table e bound D⟩

/-- S5 root entries are evaluated by the same table at the full positions. -/
theorem request_table {I U X : Type} [Finite I] [Finite U] [Finite X]
    (q : ExtensionRequest I U X) {extra : BlockCondition} (hq : q.Legal extra)
    (e : ((U ⊕ X) ⊕ Unit) ↪ ℕ) (bound : ∀ x, e x < n) :
    ∃ T ∈ tables q.height n, read e q.height T = q.full ∧
      ∀ {k : ℕ} (r : lang.Relations k) (v : Fin k → I ⊕ X),
        q.root.model.RelMap r v ↔ holds T (key e ⟨k,r⟩ (q.rootInclusion ∘ v)) = true := by
  obtain ⟨T,ht,eq⟩ := exists_table e bound q.full hq.symbols
  refine ⟨T,ht,eq,?_⟩
  intro k r v
  have a := read_rel e ht r (q.rootInclusion ∘ v)
  rw [eq] at a
  exact a


end VCSimpler.FO.Auxiliary.EffectiveDiagram
