/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:46:38 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.Bialgebra
public import CatLib.HopfAlgebra.CoendComparison
public import CatLib.HopfAlgebra.ComoduleTensor.Monoidal

/-! # Tensor comparison maps for coend comodules (EGNO 5.4.1)

In the tensor basis the canonical coaction of §1.10 is the product coaction.
This lifts the tensorator and unit comparison to isomorphisms of comodules.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal
open finiteRational RightCoaction
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C]
    (F : C ⥤ ModuleCat.{u} k) [HasCoend (bifunctor F)] [∀ X, FiniteDimensional k (F.obj X)]

local notation "Q" => Coend F

/-- Write the canonical coaction in any finite basis. -/
theorem coact_of_basis {ι : Type*} [Fintype ι] (X : C) (b : Basis ι k (F.obj X)) (x : F.obj X) :
    coact F X x = ∑ i, b i ⊗ₜ[k] coeff F X (b.coord i) x := by
  apply contract_ext
  intro l
  obtain ⟨a, rfl⟩ := (endEquivDual F).surjective l
  change contract _ (evaluate F a) _ = contract _ (evaluate F a) _
  rw [contract_evaluate, map_sum]
  simp only [contract_tmul, evaluate_coeff]
  exact (b.sum_repr _).symm

/-- Forgetting the rational action recovers the given vector-valued functor.
The linear equivalence accounts for the restriction of scalars. -/
def comparisonFiberIso : F ≅ comparison F ⋙ FiniteRightComodule.forget k Q :=
  NatIso.ofComponents (fun X => (coaction F X).underlyingEquiv.symm.toModuleIso)
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

variable [MonoidalCategory C] [F.Monoidal]

/-- Coacting on the tensor product of two vectors multiplies their coefficients. -/
theorem coact_tensor (X Y : C) (x : F.obj X) (y : F.obj Y) :
    (μ F X Y).hom.rTensor Q (combine (coact F X x) (coact F Y y)) =
      coact F (X ⊗ Y) ((μ F X Y).hom (x ⊗ₜ[k] y)) := by
  let b := finBasis k (F.obj X)
  let c := finBasis k (F.obj Y)
  rw [coact_of_basis F X b, coact_of_basis F Y c,
    coact_of_basis F _ (tensorBasis F X Y b c), Fintype.sum_prod_type]
  simp only [map_sum, LinearMap.sum_apply, combine_tmul, LinearMap.rTensor_tmul,
    coeff_mul_coeff, tensorBasis_apply, tensorBasis_coord]
  rw [Finset.sum_comm]

/-- The canonical coaction on the tensor unit is trivial. -/
theorem coact_unit (v : F.obj (𝟙_ C)) : coact F (𝟙_ C) v = v ⊗ₜ[k] (1 : Q) := by
  apply contract_ext
  intro l
  obtain ⟨a, rfl⟩ := (endEquivDual F).surjective l
  change contract _ (evaluate F a) _ = contract _ (evaluate F a) _
  rw [contract_evaluate, contract_tmul, evaluate_one, FiberEnd.app_unit]

/-- The original tensorator is colinear for the canonical coactions. -/
theorem tensorator_colinear (X Y : C) :
    IsColinear ((coaction F X).tensor (coaction F Y)) (coaction F (X ⊗ Y))
      (Functor.Monoidal.μIso F X Y).toLinearEquiv.toLinearMap := by
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact coact_tensor F X Y x y
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The unit comparison is colinear as well. -/
theorem unit_colinear : IsColinear (RightCoaction.unit k Q) (coaction F (𝟙_ C))
    (Functor.Monoidal.εIso F).toLinearEquiv.toLinearMap := by
  intro r
  exact (coact_unit F ((ε F).hom r)).symm

/-- The tensor comparison lifted to the category of comodules. -/
def comparisonTensorIso (X Y : C) :
    (comparison F).obj X ⊗ (comparison F).obj Y ≅ (comparison F).obj (X ⊗ Y) :=
  FiniteRightComodule.isoOfColinear <|
    (FiniteRightComodule.tensorEquiv_colinear ((comparison F).obj X) ((comparison F).obj Y)).trans <|
    ((underlying_colinear (coaction F X)).congr (underlying_colinear (coaction F Y))).trans <|
    (tensorator_colinear F X Y).trans (underlying_colinear (coaction F (X ⊗ Y))).symm

/-- The unit comparison lifted to the category of comodules. -/
def comparisonUnitIso : 𝟙_ (FiniteRightComodule k Q) ≅ (comparison F).obj (𝟙_ C) :=
  FiniteRightComodule.isoOfColinear <|
    FiniteRightComodule.unitEquiv_colinear.trans <|
    (unit_colinear F).trans (underlying_colinear (coaction F (𝟙_ C))).symm

local notation "U" => FiniteRightComodule.forget k Q

/-- Forgetting the unit comparison agrees with the original one via the
identification of the two underlying vector spaces. -/
theorem comparisonUnitIso_forget :
    ε U ≫ (U).map (comparisonUnitIso F).hom = ε F ≫ (comparisonFiberIso F).hom.app (𝟙_ C) :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The lifted tensorator realizes the tensor comparison of the original functor. -/
theorem comparisonTensorIso_forget (X Y : C) :
    μ U ((comparison F).obj X) ((comparison F).obj Y) ≫ (U).map (comparisonTensorIso F X Y).hom =
      ((comparisonFiberIso F).inv.app X ⊗ₘ (comparisonFiberIso F).inv.app Y) ≫
        μ F X Y ≫ (comparisonFiberIso F).hom.app (X ⊗ Y) :=
  ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

end CatLib.MatrixCoefficient
