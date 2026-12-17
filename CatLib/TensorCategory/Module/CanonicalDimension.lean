/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:59:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalDimensionChange
public import CatLib.TensorCategory.Module.CanonicalAlgebraDeligne
public import CatLib.FusionCategory.Dimension.GlobalDimension
public import CatLib.FusionCategory.Symmetric.Separability

/-! # The canonical dimension endomorphism in the fusion case

The corrected Proposition 7.21.18 identifies an endomorphism of the unit,
including in positive characteristic when the categorical dimension can
vanish. In characteristic zero this also makes multiplication after the
Frobenius coproduct an automorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj ModuleInternalHom Limits
open scoped MonoidalLeftAction
open FusionCenter FrobeniusPairing
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual

section InternalEnd
variable (k : Type*) [Field k] [IsAlgClosed k] {E M : Type*}
  [Category* E] [FusionCategory k E] [Category* M] [Abelian M] [Linear k M]
  [MonoidalLeftAction E M] [LinearModuleCategory E M k]
  {m : M} [Simple m] {A : E} (h : ModuleInternalHom E m m A)

include h in
/-- The end algebra of a simple object has exactly one copy of the tensor unit. -/
theorem connected_internalEnd : Module.finrank k (𝟙_ E ⟶ A) = 1 := by
  let : (actionRight E m).Additive := Functor.additive_of_preserves_binary_products _
  exact ((actingHomLinearEquiv k h (𝟙_ E) ≪≫ₗ
    Linear.homCongr k (λₗ[E] m) (Iso.refl m)).finrank_eq).trans
      (finrank_endomorphism_simple_eq_one k m)

/-- Corrected EGNO 7.21.16 for the end algebra of a simple module object. -/
theorem internalEnd_dimension_independent
    (φ ψ : RightModules.dualRegular (endAlgebra h).X ≅ RightModules.regular (endAlgebra h).X) :
    dimensionEnd (endAlgebra h).X ψ = dimensionEnd (endAlgebra h).X φ :=
  dimensionEnd_independent k (endAlgebra h).X φ ψ (connected_internalEnd k h)

end InternalEnd

section Connected
variable (k : Type*) [Field k] {E : Type*} [Category* E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E] (A : Mon E)
  [HasRightDual A.X] (φ : RightModules.dualRegular A.X ≅ RightModules.regular A.X)

/-- For a connected algebra, nonvanishing of the closed Frobenius diagram
implies that its middle composite is invertible. -/
theorem comul_mul_isIso_of_dimensionEnd_ne_zero (connected : Module.finrank k (𝟙_ E ⟶ A.X) = 1)
    (nz : dimensionEnd A.X φ ≠ 0) : IsIso ((ofRegularIso A.X φ).comul ≫ μ[A.X]) := by
  let := ofRegularIso A.X φ
  let d := Bimodule.comultiplicationHom A (ComonObj.comul (X := A.X))
    (isFrobenius_ofRegularIso A.X φ)
  let t := d ≫ Bimodule.multiplicationCover A
  have h : t.f ≠ 0 := by
    intro ht
    apply nz
    have z : ComonObj.comul (X := A.X) ≫ μ[A.X] = 0 := congrArg Monad.Algebra.Hom.f ht
    unfold dimensionEnd
    rw [← Category.assoc (ComonObj.comul (X := A.X)), z, zero_comp, comp_zero]
  let : IsIso t.f := isIso_of_finrank_one_end k
    ((RightModules.regularEndLinearEquiv k A.X).finrank_eq.trans connected) h
  exact Functor.map_isIso (rightModuleMonad A.X).forget t.f

end Connected

section Enveloping
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C D E : Type (u+1)}
  [Category.{u} C] [Category.{u} D] [Category.{u} E]
  [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
  (P : DeligneTensorProduct.{u,u+1} k C D E)
  [P.tensor.obj.Monoidal] (r : C ≌ D)
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (φ : RightModules.dualRegular (endAlgebra h).X ≅ RightModules.regular (endAlgebra h).X)
  (e : ∀ X : C, P.tensor.obj.obj (X, 𝟙_ D) ⊙ₗ (𝟙_ C) ≅ X)
  (f : ∀ X : C, P.tensor.obj.obj (𝟙_ C, r.functor.obj X) ⊙ₗ (𝟙_ C) ≅ X)
  (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)

include e f in
/-- The corrected (7.77) as an equality in the endomorphisms of the unit
of the enveloping category. -/
theorem exterior_dimensionEnd :
    dimensionEnd (endAlgebra h).X φ = categoricalDimOfIso k s • 𝟙 (𝟙_ E) := by
  rw [dimensionEnd_eq_trace, quantumDimension_asHom k]
  exact congrArg (fun d : k => d • 𝟙 (𝟙_ E)) (exterior_dimension k P r h φ e f s)

include e f s in
/-- Corollary 7.21.19 for fusion categories. In this case every Frobenius
isomorphism gives an invertible middle composite. -/
theorem exterior_comul_mul_isIso [CharZero k] :
    IsIso ((ofRegularIso (endAlgebra h).X φ).comul ≫ μ[(endAlgebra h).X]) := by
  let := FusionCategory.simpleUnit (C := C) k
  let := FusionCategory.simpleUnit (C := E) k
  apply comul_mul_isIso_of_dimensionEnd_ne_zero k (endAlgebra h) φ (connected_internalEnd k h)
  rw [exterior_dimensionEnd k P r h φ e f s]
  exact smul_ne_zero (categoricalDimOfIso_ne_zero k s) (id_nonzero _)

end Enveloping
end CatLib.CanonicalAlgebra
