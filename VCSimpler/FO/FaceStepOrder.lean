module

public import VCSimpler.FO.AuxiliaryRequestPaste
import VCSimpler.FO.AuxiliaryUnmarked

/-! # Preserving the full order when adjoining a diagram

Every order point of the right diagram already lies in the old structure.
Once comparisons and thresholds are typed, the embedding therefore reflects
them all, including thresholds above the height of the right diagram.
-/

@[expose] public section
namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder Construction

variable {A B M : Type} [lang.Structure A] [lang.Structure B] [lang.Structure M]
  (f : A ↪[lang] M) (g : B → M) (o : OrderLaws A) {k : ℕ}
  (r : FiniteOrderLaws k B) (inj : Function.Injective g)
  (orders : ∀ b, InOrder b → g b ∈ Set.range f)
  (sort : ∀ (t : SortTag) (x : M), InSort t x ↔
    (∃ a, x = f a ∧ InSort t a) ∨ (∃ b, x = g b ∧ InSort t b))
  (th : ∀ i x, Threshold i x ↔
    (∃ a, x = f a ∧ Threshold i a) ∨ (∃ b, x = g b ∧ Threshold i b))
  (lt : ∀ x y, Below x y ↔
    (∃ a a', x = f a ∧ y = f a' ∧ Below a a') ∨
    (∃ b b', x = g b ∧ y = g b' ∧ Below b b'))

include orders sort in
/-- The union of the sort predicates adds no order points. -/
theorem step_order_range : ∀ x : M, InOrder x → x ∈ Set.range f := by
  intro x hx
  rcases (sort .order x).mp hx with ⟨a,rfl,_⟩ | ⟨b,rfl,hb⟩
  · exact Set.mem_range_self _
  · exact orders b hb

include o r inj orders sort th lt in
/-- The order laws pass to the union at every threshold. Only the finite
order laws and injectivity are needed from the right placement. -/
theorem step_order : OrderLaws M := by
  have old := step_order_range f g orders sort
  have ord (a : A) : InOrder (f a) ↔ InOrder a := map_unary f SortTag.order.symbol a
  have ordR (b : B) (hb : InOrder b) : InOrder (g b) :=
    (sort .order _).mpr (.inr ⟨b,rfl,hb⟩)
  have typed (x y : M) (xy : Below x y) : InOrder x ∧ InOrder y := by
    rcases (lt x y).mp xy with ⟨a,b,rfl,rfl,ab⟩ | ⟨a,b,rfl,rfl,ab⟩
    · exact ⟨(ord a).mpr (o.typed _ _ ab).1,(ord b).mpr (o.typed _ _ ab).2⟩
    · exact ⟨ordR a (r.typed _ _ ab).1,ordR b (r.typed _ _ ab).2⟩
  have mem (i) (x : M) (hx : Threshold i x) : InOrder x := by
    rcases (th i x).mp hx with ⟨a,rfl,ha⟩ | ⟨b,rfl,hb⟩
    · exact (ord a).mpr (o.threshold_mem i a ha)
    · exact ordR b (r.threshold_mem i b hb)
  have threshold (i) (a : A) : Threshold i (f a) ↔ Threshold i a :=
    map_unary f (thresholdSymbol i) a
  refine ⟨?_,typed,?_,?_,?_,?_,?_,?_,mem,?_,?_⟩
  · intro s t ne x hs ht
    by_cases hx : x ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hx
      exact o.disjoint s t ne a ((map_unary f s.symbol a).mp hs)
        ((map_unary f t.symbol a).mp ht)
    have right (u : SortTag) (hu : InSort u x) : ∃ b, x = g b ∧ InSort u b :=
      ((sort u x).mp hu).resolve_left (fun ⟨a,eq,_⟩ => hx ⟨a,eq.symm⟩)
    obtain ⟨b,eb,hb⟩ := right s hs
    obtain ⟨c,ec,hc⟩ := right t ht
    obtain rfl := inj (eb.symm.trans ec)
    exact r.disjoint s t ne b hb hc
  · intro x xx
    obtain ⟨a,rfl⟩ := old x (typed _ _ xx).1
    exact o.irrefl a ((map_below f a a).mp xx)
  · intro x y z xy yz
    obtain ⟨a,rfl⟩ := old x (typed _ _ xy).1
    obtain ⟨b,rfl⟩ := old y (typed _ _ xy).2
    obtain ⟨c,rfl⟩ := old z (typed _ _ yz).2
    exact (map_below f a c).mpr (o.trans a b c
      ((map_below f a b).mp xy) ((map_below f b c).mp yz))
  · intro x y hx hy
    obtain ⟨a,rfl⟩ := old x hx
    obtain ⟨b,rfl⟩ := old y hy
    rw [f.injective.eq_iff,map_below,map_below]
    exact o.linear a b ((ord a).mp hx) ((ord b).mp hy)
  · intro x y xy
    obtain ⟨a,rfl⟩ := old x (typed _ _ xy).1
    obtain ⟨b,rfl⟩ := old y (typed _ _ xy).2
    obtain ⟨c,ac,cb⟩ := o.dense a b ((map_below f a b).mp xy)
    exact ⟨f c,(map_below f a c).mpr ac,(map_below f c b).mpr cb⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := old x hx
    obtain ⟨b,ba⟩ := o.noMin a ((ord a).mp hx)
    exact ⟨f b,(map_below f b a).mpr ba⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := old x hx
    obtain ⟨b,ab⟩ := o.noMax a ((ord a).mp hx)
    exact ⟨f b,(map_below f a b).mpr ab⟩
  · intro i
    obtain ⟨a,ha,unique⟩ := o.singleton i
    refine ⟨f a,(threshold i a).mpr ha,?_⟩
    intro x hx
    obtain ⟨b,rfl⟩ := old x (mem i x hx)
    exact congrArg f (unique b ((threshold i b).mp hx))
  · intro i x y hx hy
    obtain ⟨a,rfl⟩ := old x (mem _ _ hx)
    obtain ⟨b,rfl⟩ := old y (mem _ _ hy)
    exact (map_below f a b).mpr (o.increasing i a b
      ((threshold i a).mp hx) ((threshold (i+1) b).mp hy))

end VCSimpler.FO.Auxiliary.FaceWeight
