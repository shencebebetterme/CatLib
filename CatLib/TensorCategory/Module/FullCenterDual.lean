/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:52:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.FullCenterFamilies
public import CatLib.TensorCategory.Module.DualCenterTensor
public import CatLib.FusionCategory.AlgebraModuleAction

/-! # The full center and the unit of the dual category

Write J for the central action Z(C) → Z(C*_M). The equivariance law for a
natural family Z ⊙ m → m says exactly that it defines a map UJ(Z) → Id_M
in the dual category. For M = C_A, this represents central maps UZ → A.
See Davydov, *Centre of an algebra*, §§5–6.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits MonObj
open scoped MonoidalLeftAction CategoryTheory.Obj
open DualModuleCategory
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace ModuleCentralFamily
variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  (M : Type*) [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [∀ X : C, (actionLeft M X).Linear k] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- Families φ_m : Z ⊙ m → m correspond to morphisms UJ(Z) → 𝟙 in C*_M. -/
def dualHomEquiv (Z : Center C) : ModuleCentralFamily M Z ≃
    (centralActionObj k Z ⟶ 𝟙_ (DualModuleCategory C M k)) where
  toFun t := (ObjectProperty.homMk (show ModuleFunctor.centralTranslation Z ⟶
      ModuleFunctor.id C M from ⟨t.transformation, fun X m => by
    change (centralActionIso Z X m).inv ≫ t.transformation.app (X ⊙ₗ m) =
      X ⊴ₗ t.transformation.app m ≫ 𝟙 _
    rw [t.compatible, Iso.inv_hom_id_assoc, Category.comp_id]⟩)).mop
  invFun f := {
    transformation := f.unmop.hom.hom
    compatible X m := by
      have eq := f.unmop.hom.comm X m
      change (centralActionIso Z X m).inv ≫ f.unmop.hom.hom.app (X ⊙ₗ m) =
        X ⊴ₗ f.unmop.hom.hom.app m ≫ 𝟙 _ at eq
      rw [Category.comp_id] at eq
      rw [← eq, Iso.hom_inv_id_assoc] }
  left_inv t := rfl
  right_inv f := rfl

end ModuleCentralFamily

namespace FullCenter
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {A : C} [MonObj A] (P : FullCenter A)
local notation "M" => RightModules A
local notation "D" => DualModuleCategory C M k
local notation "J" => centerAction C M k
local instance (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2

/-- The full center represents the functor Z ↦ Hom_{C*}(UJ(Z), Id). -/
def dualHomEquiv (Z : Center C) : (Z ⟶ P.obj) ≃ (((J).obj Z).1 ⟶ 𝟙_ D) :=
  (P.homEquiv Z).trans (familyEquiv.trans (ModuleCentralFamily.dualHomEquiv k M Z))

/-- Evaluation ε : UJ(Z(A)) → Id acts by the universal central map on each module. -/
def dualEvaluation : ((J).obj P.obj).1 ⟶ 𝟙_ D :=
  ModuleCentralFamily.dualHomEquiv k M P.obj (toFamily P.map P.central)

/-- The representative f : Z → Z(A) acts by UJ(f) followed by evaluation. -/
theorem dualHomEquiv_apply {Z : Center C} (f : Z ⟶ P.obj) :
    dualHomEquiv k P Z f = ((J).map f).f ≫ dualEvaluation k P := by
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  apply NatTrans.ext
  funext m
  exact operationHom_precomp f P.map P.central m

/-- The evaluation of the product on m is the composite of the two operations. -/
theorem dualEvaluation_mul :
    (μ[(J).obj P.obj]).f ≫ dualEvaluation k P =
      (dualEvaluation k P ⊗ₘ dualEvaluation k P) ≫ (λ_ (𝟙_ D)).hom := by
  change ((Functor.Monoidal.μIso (J) P.obj P.obj).hom.f ≫ ((J).map μ[P.obj]).f) ≫ _ = _
  rw [Category.assoc, ← dualHomEquiv_apply]
  have mul : μ[P.obj].f ≫ P.map = product P.map P.map := P.fac _ _
  have eq : P.homEquiv (P.obj ⊗ P.obj) μ[P.obj] =
      ⟨product P.map P.map, product_central P.central P.central⟩ := Subtype.ext mul
  unfold dualHomEquiv
  rw [Equiv.trans_apply, eq, MonoidalCategory.tensorHom_def']
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  apply NatTrans.ext
  funext m
  let op := operationHom P.map P.central m
  change (αₗ P.obj.1 P.obj.1 m).inv ≫ operationHom _ (product_central P.central P.central) m =
    (P.obj.1 ⊴ₗ op ≫ op) ≫ 𝟙 m
  rw [Category.comp_id, operationHom_product, Iso.inv_hom_id_assoc]

end FullCenter
end CatLib
