/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:19:42 +08:00
-/
import CatLib.FusionCategory.Grading.ProductCriterion

/-! # Balanced equivalence tests for fixed-base Brauer–Picard data -/

noncomputable section
open CategoryTheory CatLib FusionGrading
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    (X Y : FixedExtension k G B)

/-- No hypothesis on the cardinality of G is needed on homogeneous objects. -/
example (h : X.Equivalent Y) :
    ∃ j : X.2.products.ProductIso Y.2.products,
      j.Intertwines X.2.associator.val Y.2.associator.val :=
  (X.equivalent_iff_productIso Y).mp h

example (j : X.2.products.ProductIso Y.2.products)
    (h : j.Intertwines X.2.associator.val Y.2.associator.val) :
    X.Equivalent Y := (X.equivalent_iff_productIso Y).mpr ⟨j,h⟩

example [Finite G] (h : X.realize.classOf = Y.realize.classOf) : X.1 = Y.1 :=
  X.classFunction_eq Y ((X.realize_eq_iff Y).mp h)

example [Finite G] (j : X.2.products.ProductIso Y.2.products)
    (h : j.Intertwines X.2.associator.val Y.2.associator.val) :
    (Quotient.mk (FixedExtension.equivalence k G B) X) = Quotient.mk _ Y :=
  Quotient.sound (X.equivalent_of_productIso Y j h)

#print axioms FixedExtension.equivalent_iff_productIso
#print axioms FixedExtension.realize_eq_iff_productIso
#print axioms FixedExtension.classFunction_eq
