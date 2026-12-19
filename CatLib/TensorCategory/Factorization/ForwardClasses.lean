/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:26:11 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ForwardExistence
public import CatLib.TensorCategory.Factorization.ForwardComparison

/-! # The forward map on equivalence classes of marked extensions -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.Extension
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
open ExteriorRight
variable {k : Type v} [Field k] {A C M : Type*} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M]
    {T : DeligneTensorProduct.{v,v+1} k C M N}

variable [LinearModuleCategory A M k]
    {Q D : Type*} [Category.{v} Q] [Category.{v} D]
    [FiniteTensorCategory k Q] [FiniteTensorCategory k D]
    (a : DualModel k A M Q) (c : DualModel k C C D)
    (X : Extension A T)

open FiniteFactorization

omit [LinearModuleCategory A M k] [FiniteAbelianCategory k M] in
theorem equivalent_refl : X.Equivalent X := by
  let := rightAction T
  refine ⟨𝟭 X.middle,inferInstance,inferInstance,inferInstance,Functor.rightUnitor _,
    (Functor.leftUnitor _).symm,inferInstance,?_,?_⟩
  · exact (inferInstance : (Functor.leftUnitor X.quotient).inv.IsMonoidal)
  · intro b m
    change 𝟙 _ ≫ (X.quotient.map (𝟙 _)).unmop.hom.hom.app _ ≫ _ = _
    rw [CategoryTheory.Functor.map_id,Category.id_comp]
    exact Category.id_comp _

variable [IsAlgClosed k] (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)

variable (T) in
/-- Basak–Gelaki 5.1(1). The marked relative extension determines a
factorization class with the two fixed endpoint duals. -/
def alpha : ExtensionClasses A T → ExFac k D Q :=
  Quot.lift (fun Y => Quot.mk Diagram.Equivalent (exists_forward a c Y ta nz).choose)
    (fun X Y h => (Quot.sound (IsForward.compare a c h
      (exists_forward a c X ta nz).choose_spec
      (exists_forward a c Y ta nz).choose_spec)).symm)

include ta nz in
/-- Every forward diagram gives the same class, independently of the
realization of the middle dual and of the two comparisons. -/
theorem alpha_eq {Z : Diagram k D Q} (h : IsForward a c X Z) :
    alpha T a c ta nz (Quot.mk Extension.Equivalent X) = Quot.mk Diagram.Equivalent Z := by
  exact Quot.sound (IsForward.compare a c X.equivalent_refl h
    (exists_forward a c X ta nz).choose_spec)

variable (T) in
/-- The forward map under the exactness and indecomposability
hypotheses of Theorem 5.1. -/
def alphaM (ex : IsExactModuleAction A M) (ind : IsIndecomposableModuleCategory k A M)
    (m : ∃ x : M, ¬ IsZero x) : ExtensionClasses A T → ExFac k D Q :=
  alpha T a c (ind.transitive k ex) m

end CatLib.RelativeSequence.Extension
