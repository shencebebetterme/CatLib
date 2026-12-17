/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:15:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardCoherence

/-! # Multiplication systems and the third obstruction for classes

An assignment `c(g)` of invertible bimodule classes has no preferred
representatives. The action on the center, in contrast, is canonical on
classes, so the obstruction may be computed on any presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib.InvertibleBimoduleClass
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {G : Type u} [Group G] {c : G → InvertibleBimoduleClass.{u+1,u} k C C}

/-- Choose representatives with the specified value at the identity. -/
theorem exists_representatives_at_one (M : InvertibleBimoduleRepresentative.{u+1,u} k C C)
    (h : c 1 = of M) :
    ∃ N : G → InvertibleBimoduleRepresentative.{u+1,u} k C C,
      N 1 = M ∧ ∀ g, of (N g) = c g := by
  classical
  have rep (g : G) : ∃ m : InvertibleBimoduleRepresentative.{u+1,u} k C C, of m = c g :=
    Quotient.exists_rep (c g)
  choose n hn using rep
  refine ⟨fun g => if g = 1 then M else n g, ite_eq_left rfl, ?_⟩
  intro g
  by_cases e : g = 1
  · subst g
    exact (congrArg of (ite_eq_left rfl)).trans h.symm
  · exact (congrArg of (ite_eq_right e)).trans (hn g)

namespace IsMultiplicative
variable (t : IsMultiplicative c)

include t in
/-- Reindex the group once to form cohomology in the universe of the
underlying category of the center. -/
theorem onLift : IsMultiplicative (fun g : ULift.{u+1} G => c g.down) :=
  fun g h => t g.down h.down

variable [IsAlgClosed k] [CharZero k]

/-- Evaluate the vanishing criterion on any choice of universal products.
The representative used for the computation need not admit a reassociation. -/
theorem obstruction₃_eq_zero_iff_presentation (P : PicardMultiplication k G C)
    (h : P.classOf = c) :
    t.onLift.obstruction₃ = 0 ↔ P.obstruction₃ = 0 :=
  t.onLift.obstruction₃_eq_zero_congr P.liftedClass_multiplicative
    (funext fun i => congrFun h.symm i.down)

/-- Any system of universal products with balanced reassociation kills
the third obstruction of its classes. -/
theorem obstruction₃_eq_zero_of_reassociation (P : PicardMultiplication k G C)
    (h : P.classOf = c) {a : P.Reassociation} (ha : P.CompatibleReassociation a) :
    t.onLift.obstruction₃ = 0 :=
  (t.obstruction₃_eq_zero_iff_presentation P h).mpr ha.obstruction₃_eq_zero

end IsMultiplicative
end CatLib.InvertibleBimoduleClass
