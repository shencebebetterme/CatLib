import CatLib.CategoryTheory.Linear.WeightedColors

/-! # Specializing formal colorings to point masses, the empty family, and a split component -/

noncomputable section
open CatLib.WeightedColors
open scoped Classical

variable {ι L k : Type*} [Fintype ι] [Fintype L] [CommSemiring k]

example (v : (ι → L) → k) (c : ι → L) :
    extend v (fun i => Pi.single (c i) (1 : k)) = v c :=
  extend_single v c

example (v : (ι → L) → k) (w : ι → L → k) (i : ι) (x y : L → k) :
    extend v (Function.update w i (x + y)) =
      extend v (Function.update w i x) + extend v (Function.update w i y) :=
  (extend v).map_update_add w i x y

example (v : (Empty → L) → k) (w : L → k) :
    extend v (fun _ => w) = v Empty.elim :=
  (extend_empty v _).trans (congrArg v (Subsingleton.elim _ _))

example (v : (Unit → L) → k) (w : L → k) :
    extend v (fun _ => w) = ∑ x, w x * v (fun _ => x) :=
  extend_punit v w

example (v : (ι → L) → k) (u w : L → k) :
    extend (fun c : ι ⊕ Unit → L => v (c ∘ Sum.inl) * u (c (.inr ()))) (fun _ => w) =
      extend v (fun _ => w) * ∑ x, w x * u x := by
  exact (extend_split v (fun c : Unit → L => u (c ())) (fun _ => w)).trans
    (congrArg (_ * ·) (extend_punit _ w))

#print axioms extend_apply
#print axioms extend_single
#print axioms extend_eq_iff
#print axioms extendEquiv
#print axioms extend_empty
#print axioms extend_punit
#print axioms extend_split
