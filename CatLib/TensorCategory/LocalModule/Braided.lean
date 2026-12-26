/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.LocalModule.Action
public import CatLib.TensorCategory.Condensation.ExtensionEquivalence

/-! # Tensor quotients of local modules

The tensor, unit and braiding on local modules are those of the full subcategory.
The following formulas express their underlying arrows in the ambient category.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.LocalModules
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The ambient tensor product maps onto the tensor product over the algebra. -/
abbrev tensorπ (M N : LocalModules A) : M.obj.A ⊗ N.obj.A ⟶ (M ⊗ N).obj.A :=
  RightModules.tensorQuotient M.obj N.obj

/-- A balanced map on two local modules factors through their tensor product. -/
abbrev tensorDesc {M N : LocalModules A} {Z : C} (f : M.obj.A ⊗ N.obj.A ⟶ Z)
    (h : M.obj.a ▷ N.obj.A ≫ f = (α_ M.obj.A A N.obj.A).hom ≫
      M.obj.A ◁ ((β_ A N.obj.A).hom ≫ N.obj.a) ≫ f) :
    (M ⊗ N).obj.A ⟶ Z := RightModules.tensorDesc M.obj N.obj f h

/-- The projection equalizes the right action on the first factor and the left action on the
second. -/
theorem tensorπ_condition (M N : LocalModules A) :
    M.obj.a ▷ N.obj.A ≫ tensorπ M N =
      (α_ M.obj.A A N.obj.A).hom ≫ M.obj.A ◁ ((β_ A N.obj.A).hom ≫ N.obj.a) ≫ tensorπ M N :=
  RightModules.tensorQuotient_balanced M.obj N.obj

/-- The morphism induced on the tensor product restricts to the given one. -/
@[reassoc (attr := simp)]
theorem tensorπ_desc {M N : LocalModules A} {Z : C} (f : M.obj.A ⊗ N.obj.A ⟶ Z)
    (h : M.obj.a ▷ N.obj.A ≫ f = (α_ M.obj.A A N.obj.A).hom ≫ M.obj.A ◁ ((β_ A N.obj.A).hom ≫ N.obj.a) ≫ f) :
    tensorπ M N ≫ tensorDesc f h = f :=
  RightModules.tensorQuotient_desc M.obj N.obj f h

/-- The algebra acts on `M ⊗_A N` through the second factor. -/
@[reassoc]
theorem tensorπ_act (M N : LocalModules A) :
    tensorπ M N ▷ A ≫ (M ⊗ N).obj.a = (α_ M.obj.A N.obj.A A).hom ≫ M.obj.A ◁ N.obj.a ≫ tensorπ M N :=
  RightModules.tensorQuotient_action M.obj N.obj

/-- `M ⊗_A f` is induced by `M ⊗ f`. -/
@[reassoc]
theorem tensorπ_whiskerLeft (M : LocalModules A) {N₁ N₂ : LocalModules A} (f : N₁ ⟶ N₂) :
    tensorπ M N₁ ≫ (M ◁ f).hom.f = M.obj.A ◁ f.hom.f ≫ tensorπ M N₂ := by
  have h := Functor.LaxMonoidal.μ_natural_right (forget A) M f
  rw [forget_tensorator, forget_tensorator] at h
  exact h.symm

/-- `f ⊗_A N` is induced by `f ⊗ N`. -/
@[reassoc]
theorem tensorπ_whiskerRight {M₁ M₂ : LocalModules A} (f : M₁ ⟶ M₂) (N : LocalModules A) :
    tensorπ M₁ N ≫ (f ▷ N).hom.f = f.hom.f ▷ N.obj.A ≫ tensorπ M₂ N := by
  have h := Functor.LaxMonoidal.μ_natural_left (forget A) f N
  rw [forget_tensorator, forget_tensorator] at h
  exact h.symm

/-- The associator of local modules is induced by the associator of the ambient category. -/
@[reassoc]
theorem tensorπ_associator (M N K : LocalModules A) :
    tensorπ M N ▷ K.obj.A ≫ tensorπ (M ⊗ N) K ≫ (α_ M N K).hom.hom.f =
      (α_ M.obj.A N.obj.A K.obj.A).hom ≫ M.obj.A ◁ tensorπ N K ≫ tensorπ M (N ⊗ K) := by
  have h := Functor.LaxMonoidal.associativity (forget A) M N K
  simp only [forget_tensorator] at h
  exact h

/-- The inverse associator of local modules is induced by the inverse associator of the
ambient category. -/
@[reassoc]
theorem tensorπ_associator_inv (M N K : LocalModules A) :
    M.obj.A ◁ tensorπ N K ≫ tensorπ M (N ⊗ K) ≫ (α_ M N K).inv.hom.f =
      (α_ M.obj.A N.obj.A K.obj.A).inv ≫ tensorπ M N ▷ K.obj.A ≫ tensorπ (M ⊗ N) K := by
  have h := Functor.LaxMonoidal.associativity_inv (forget A) M N K
  simp only [forget_tensorator] at h
  exact h

/-- The left unitor of local modules is induced by the left action. -/
@[reassoc]
theorem tensorπ_leftUnitor (M : LocalModules A) :
    tensorπ (𝟙_ (LocalModules A)) M ≫ (λ_ M).hom.hom.f = (β_ A M.obj.A).hom ≫ M.obj.a :=
  quotient_leftUnitor M.obj

/-- The right unitor of local modules is induced by the action. -/
@[reassoc]
theorem tensorπ_rightUnitor (M : LocalModules A) :
    tensorπ M (𝟙_ (LocalModules A)) ≫ (ρ_ M).hom.hom.f = M.obj.a :=
  quotient_rightUnitor A M.obj

/-- The braiding of local modules is induced by the braiding of the ambient category. -/
@[reassoc] theorem tensorπ_braiding (M N : LocalModules A) :
    tensorπ M N ≫ (β_ M N).hom.hom.f = (β_ M.obj.A N.obj.A).hom ≫ tensorπ N M :=
  quotient_braiding A M N

/-- The inverse braiding of local modules is induced by the inverse braiding of the ambient
category. -/
theorem tensorπ_braiding_inv (M N : LocalModules A) :
    tensorπ N M ≫ (β_ M N).inv.hom.f = (β_ M.obj.A N.obj.A).inv ≫ tensorπ M N := by
  rw [← cancel_epi (β_ M.obj.A N.obj.A).hom, ← Category.assoc, ← tensorπ_braiding,
    Category.assoc, ← comp_val, Iso.hom_inv_id, id_val, Category.comp_id, Iso.hom_inv_id_assoc]

end CatLib.LocalModules
