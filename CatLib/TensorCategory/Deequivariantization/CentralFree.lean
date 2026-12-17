/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:45:06 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.CentralTensor
public import CatLib.TensorCategory.Module.TensorByBimodule
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The free-module functor is strong monoidal

For a commutative algebra in the center, insertion of its unit
identifies `X ⊗ M` with `(X ⊗ A) ⊗_A M`. Applying this to a free module
identifies the oplax tensorator of the free-forgetful adjunction.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralMonObj
open RightModules
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
  (A : C) [MonObj A] [CentralMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local notation "T" => rightModuleMonad A

/-- The canonical base-change isomorphism `X ⊙ M ≅ F(X) ⊗_A M` of right modules. -/
def freeTensorIso (X : C) (M : RightModules A) : X ⊙ₗ M ≅ (T).free.obj X ⊗ M :=
  (actionLeft (RightModules A) X).mapIso (λ_ M).symm ≪≫
    tensorByBimodule.lineator (bimodule (Mon.mk A) M) (𝟙_ (RightModules A)) X

private theorem leftUnitor_inv_carrier (M : RightModules A) :
    (λ_ M).inv.f = (λ_ M.A).inv ≫ η[A] ▷ M.A ≫ tensorQuotient (𝟙_ (RightModules A)) M := by
  have u := Functor.LaxMonoidal.left_unitality (T).forget M
  rw [forget_tensorator] at u
  have eta : Functor.LaxMonoidal.ε (T).forget = η[A] := by
    change η[A] ≫ (𝟙 _ ≫ 𝟙 _) = _; simp
  rw [eta] at u
  have cancel := ((T).forget.mapIso (λ_ M)).isIso_hom
  apply (cancel_mono ((T).forget.map (λ_ M).hom)).mp
  change ((T).forget.map (λ_ M).inv) ≫ _ = _
  rw [← (T).forget.map_comp, Iso.inv_hom_id, (T).forget.map_id]
  simp only [Category.assoc]
  erw [← u, Iso.inv_hom_id]
  rfl

/-- The forward map on carriers inserts `η : 𝟙 ⟶ A` and projects to the balanced quotient. -/
theorem freeTensorIso_hom (X : C) (M : RightModules A) :
    (freeTensorIso A X M).hom.f = ((T).η.app X) ▷ M.A ≫ tensorQuotient ((T).free.obj X) M := by
  let P := bimodule (Mon.mk A) M
  let I := 𝟙_ (RightModules A)
  change (𝟙 X ⊗ₘ (λ_ M).inv.f) ≫ (tensorByBimodule.underlyingLineator P I X).hom = _
  rw [id_tensorHom, leftUnitor_inv_carrier, whiskerLeft_comp, whiskerLeft_comp, Category.assoc,
    Category.assoc]
  change _ ≫ _ ≫ X ◁ tensorByBimodule.π P I ≫ _ = _
  rw [tensorByBimodule.π_lineator]
  change _ = ((ρ_ X).inv ≫ X ◁ η[A]) ▷ M.A ≫ tensorByBimodule.π P (X ⊙ₗ I)
  monoidal

/-- The free module on the unit is the regular module by `𝟙 ⊗ A ≅ A`. -/
def freeTensorUnitIso : (T).free.obj (𝟙_ C) ≅ 𝟙_ (RightModules A) :=
  Monad.Algebra.isoMk (λ_ A) (by
    change (λ_ A).hom ▷ A ≫ μ[A] = ((α_ _ _ _).hom ≫ _ ◁ μ[A]) ≫ (λ_ A).hom
    simp)

/-- The free tensor comparison sends `F(X ⊗ Y)` isomorphically to `F(X) ⊗_A F(Y)`. -/
def freeTensoratorIso (X Y : C) : (T).free.obj (X ⊗ Y) ≅ (T).free.obj X ⊗ (T).free.obj Y :=
  RightModules.tensorModuleAssoc A X Y (𝟙_ (RightModules A)) ≪≫ freeTensorIso A X ((T).free.obj Y)

/-- The inverse unit comparison is the canonical unitor on the free module. -/
theorem free_η_aux :
  letI := (T).adj.leftAdjointOplaxMonoidal
  Functor.OplaxMonoidal.η (T).free = (freeTensorUnitIso A).hom := by
  apply ((T).adj.homEquiv _ _).injective
  change (T).adj.homEquiv _ _ (((T).adj.homEquiv _ _).symm _) = _
  rw [Equiv.apply_symm_apply]
  simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
  change η[A] ≫ (𝟙 _ ≫ 𝟙 _) = ((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ η[A]) ≫ (λ_ A).hom
  monoidal

/-- On the adjoint oplax structure the comparison is insertion of the unit. -/
theorem free_δ_aux (X Y : C) :
  letI := (T).adj.leftAdjointOplaxMonoidal
  Functor.OplaxMonoidal.δ (T).free X Y = (freeTensoratorIso A X Y).hom := by
  apply ((T).adj.homEquiv _ _).injective
  change (T).adj.homEquiv _ _ (((T).adj.homEquiv _ _).symm _) = _
  rw [Equiv.apply_symm_apply, forget_tensorator]
  simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
  have un (Z : C) : (T).adj.unit.app Z = (T).η.app Z := Category.comp_id _
  change (((T).adj.unit.app X ⊗ₘ (T).adj.unit.app Y) ≫ _) = _
  rw [un, un]
  change (((ρ_ X).inv ≫ X ◁ η[A]) ⊗ₘ ((ρ_ Y).inv ≫ Y ◁ η[A])) ≫ _ =
    ((ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ η[A]) ≫
      (α_ X Y A).hom ≫ (freeTensorIso A X ((T).free.obj Y)).hom.f
  rw [freeTensorIso_hom]
  change _ = _ ≫ _ ≫ ((ρ_ X).inv ≫ X ◁ η[A]) ▷ (Y ⊗ A) ≫ _
  simp only [Category.assoc, MonoidalCategory.tensorHom_def']
  monoidal

/-- Free induction `F : C ⥤ C_A` is strong monoidal. Its inverse tensorator
inserts the algebra unit between the two free factors. -/
scoped instance freeMonoidal : (T).free.Monoidal := by
  letI := (T).adj.leftAdjointOplaxMonoidal
  letI : IsIso (Functor.OplaxMonoidal.η (T).free) := (free_η_aux A) ▸ (freeTensorUnitIso A).isIso_hom
  letI (X Y : C) : IsIso (Functor.OplaxMonoidal.δ (T).free X Y) :=
    (free_δ_aux A X Y) ▸ (freeTensoratorIso A X Y).isIso_hom
  exact Functor.Monoidal.ofOplaxMonoidal _

/-- The inverse unit comparison `F(𝟙) ⟶ A` is the left unitor. -/
theorem free_η : Functor.OplaxMonoidal.η (T).free = (freeTensorUnitIso A).hom :=
  free_η_aux A

/-- The inverse tensorator `F(X ⊗ Y) ⟶ F(X) ⊗_A F(Y)` inserts the algebra unit. -/
theorem free_δ (X Y : C) :
    Functor.OplaxMonoidal.δ (T).free X Y = (freeTensoratorIso A X Y).hom :=
  free_δ_aux A X Y

/-- The inverse tensorator on carriers sends `(x ⊗ y) ⊗ a` to `(x ⊗ 1) ⊗_A (y ⊗ a)`. -/
theorem free_δ_carrier (X Y : C) :
    (Functor.OplaxMonoidal.δ (T).free X Y).f = (α_ X Y A).hom ≫
      ((T).η.app X) ▷ (Y ⊗ A) ≫ tensorQuotient ((T).free.obj X) ((T).free.obj Y) := by
  rw [free_δ]
  change (α_ X Y A).hom ≫ (freeTensorIso A X ((T).free.obj Y)).hom.f = _
  rw [freeTensorIso_hom]
  rfl

end CatLib.CentralMonObj
