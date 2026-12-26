/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.LocalModule
public import Mathlib.CategoryTheory.Monoidal.Bimod

@[expose] public section
/-!
# The left action on a local module, and projections of bimodule tensor products

A right module `M` over a commutative algebra `A` of a braided monoidal category becomes a left
module through the braiding, `A ⊗ M ⟶ M ⊗ A ⟶ M`, and the two actions commute.  This file proves
the laws of that left action for local modules, in the form in which
`Mathlib.CategoryTheory.Monoidal.Bimod` asks for them, and describes the associator and the
unitors of Mathlib's bimodules on the projections from the plain tensor products.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj BraidedCategory Limits

namespace CatLib.LocalModules
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

/-- The unit of `A` acts trivially from the left. -/
theorem lact_one (M : LocalModules A) :
    η[A] ▷ M.obj.A ≫ (β_ A M.obj.A).hom ≫ M.obj.a = (λ_ M.obj.A).hom :=
  M.obj.action.braidedLeftAction_unit

/-- Morphisms of local modules commute with the left actions. -/
theorem hom_lact {M N : LocalModules A} (f : M ⟶ N) :
    ((β_ A M.obj.A).hom ≫ M.obj.a) ≫ f.hom.f = A ◁ f.hom.f ≫ (β_ A N.obj.A).hom ≫ N.obj.a := by
  rw [Category.assoc, hom_comm f, braiding_naturality_right_assoc]

/-- On a local module the left action through the braiding `c_{A,M}` is also the left action
through the inverse braiding `c_{M,A}⁻¹`. -/
theorem lact_eq_inv (M : LocalModules A) :
    (β_ A M.obj.A).hom ≫ M.obj.a = (β_ M.obj.A A).inv ≫ M.obj.a :=
  (isLocalModule_iff M.obj).mp M.property

variable [IsCommMonObj A]

/-- Acting twice is insensitive to the order of the two factors of `A`. -/
theorem act_comm (M : LocalModules A) :
    M.obj.A ◁ (β_ A A).hom ≫ (α_ M.obj.A A A).inv ≫ M.obj.a ▷ A ≫ M.obj.a =
      (α_ M.obj.A A A).inv ≫ M.obj.a ▷ A ≫ M.obj.a := by
  rw [← M.act_mul, ← Category.assoc, ← whiskerLeft_comp, IsCommMonObj.mul_comm]

/-- The left action is associative. -/
theorem lact_mul (M : LocalModules A) :
    μ[A] ▷ M.obj.A ≫ (β_ A M.obj.A).hom ≫ M.obj.a =
      (α_ A A M.obj.A).hom ≫ A ◁ ((β_ A M.obj.A).hom ≫ M.obj.a) ≫ (β_ A M.obj.A).hom ≫ M.obj.a :=
  M.obj.action.braidedLeftAction_assoc

/-- The left and the right action commute. -/
theorem lact_act (M : LocalModules A) :
    ((β_ A M.obj.A).hom ≫ M.obj.a) ▷ A ≫ M.obj.a =
      (α_ A M.obj.A A).hom ≫ A ◁ M.obj.a ≫ (β_ A M.obj.A).hom ≫ M.obj.a :=
  M.obj.action.braidedLeftAction_middle

end CatLib.LocalModules

namespace CatLib.TensorCategory

section Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The associator of bimodules on the projections from the plain tensor products. -/
theorem bimod_π_associator_hom {R S T U : Mon C} (P : Bimod R S) (Q : Bimod S T)
    (L : Bimod T U) :
    (coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft)) ▷ L.X ≫
      coequalizer.π ((P.tensorBimod Q).actRight ▷ L.X)
        ((α_ _ _ _).hom ≫ (P.tensorBimod Q).X ◁ L.actLeft) ≫
      Bimod.AssociatorBimod.hom P Q L =
    (α_ P.X Q.X L.X).hom ≫
      P.X ◁ coequalizer.π (Q.actRight ▷ L.X) ((α_ _ _ _).hom ≫ Q.X ◁ L.actLeft) ≫
      coequalizer.π (P.actRight ▷ (Q.tensorBimod L).X)
        ((α_ _ _ _).hom ≫ P.X ◁ (Q.tensorBimod L).actLeft) := by
  have h1 : coequalizer.π ((P.tensorBimod Q).actRight ▷ L.X)
        ((α_ _ _ _).hom ≫ (P.tensorBimod Q).X ◁ L.actLeft) ≫
      Bimod.AssociatorBimod.hom P Q L = Bimod.AssociatorBimod.homAux P Q L :=
    coequalizer.π_desc _ _
  have h2 : (coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft)) ▷ L.X ≫
      Bimod.AssociatorBimod.homAux P Q L = (α_ P.X Q.X L.X).hom ≫
      P.X ◁ coequalizer.π (Q.actRight ▷ L.X) ((α_ _ _ _).hom ≫ Q.X ◁ L.actLeft) ≫
      coequalizer.π (P.actRight ▷ (Q.tensorBimod L).X)
        ((α_ _ _ _).hom ≫ P.X ◁ (Q.tensorBimod L).actLeft) :=
    π_tensor_id_preserves_coequalizer_inv_desc _ _ _ _
  exact (congrArg (_ ≫ ·) h1).trans h2

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The left unitor of bimodules on the projection from the plain tensor product. -/
theorem bimod_π_leftUnitor_hom {R S : Mon C} (P : Bimod R S) :
    coequalizer.π ((Bimod.regular R).actRight ▷ P.X)
        ((α_ _ _ _).hom ≫ (Bimod.regular R).X ◁ P.actLeft) ≫
      Bimod.LeftUnitorBimod.hom P = P.actLeft :=
  coequalizer.π_desc _ _

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The right unitor of bimodules on the projection from the plain tensor product. -/
theorem bimod_π_rightUnitor_hom {R S : Mon C} (P : Bimod R S) :
    coequalizer.π (P.actRight ▷ (Bimod.regular S).X)
        ((α_ _ _ _).hom ≫ P.X ◁ (Bimod.regular S).actLeft) ≫
      Bimod.RightUnitorBimod.hom P = P.actRight :=
  coequalizer.π_desc _ _

end Bimod

end CatLib.TensorCategory
