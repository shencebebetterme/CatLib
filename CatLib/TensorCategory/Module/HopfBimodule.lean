/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:13:17 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalGenerator
public import CatLib.TensorCategory.Module.RankOneYoneda
public import CatLib.TensorCategory.Module.FiniteModules

/-! # Hopf bimodules and the fundamental theorem (EGNO 7.18.1, 7.18.5)

Write `E` for the acting category and `J` for the exterior product.
Only the formula for the action of a pure tensor on the unit is needed
for the two free-module comparisons. This works with any choice of the
objects representing the internal Homs out of the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type*} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))

/-- EGNO 7.18.1. Right modules for the internal endomorphism algebra of the unit. -/
abbrev Modules := RightModules (endAlgebra (h (𝟙_ C))).X

/-- The internal Homs used in the definition exist by the orbit adjunction. -/
def internalHom (ex : IsExactModuleAction E C) (V : C) :
    ModuleInternalHom E (𝟙_ C) V
      ((DualModuleCategory.orbitRightAdjointData (C := E) k ex (𝟙_ C)).1.obj.toFunctor.obj V) :=
  DualModuleCategory.orbitRightInternalHom
    (DualModuleCategory.orbitRightAdjointData (C := E) k ex (𝟙_ C)).2 V

/-- The lineator identifies a free module with the comparison at a translate.
The isomorphism is in right modules, so in particular respects multiplication. -/
def freeOrbitIso : (rightModuleMonad (endAlgebra (h (𝟙_ C))).X).free ≅
    actionRight E (𝟙_ C) ⋙ comparison h :=
  NatIso.ofComponents (fun X =>
    (actionLeft _ X).mapIso (comparisonGeneratorIso h).symm ≪≫
      comparisonLineator h X (𝟙_ C)) (by
    intro X Y f
    apply Monad.Algebra.Hom.ext
    change f ▷ H (𝟙_ C) ≫ ((𝟙 Y ⊗ₘ 𝟙 (H (𝟙_ C))) ≫ (lineator h Y (𝟙_ C)).hom) =
      ((𝟙 X ⊗ₘ 𝟙 (H (𝟙_ C))) ≫ (lineator h X (𝟙_ C)).hom) ≫
        (functor h).map (f ⊵ₗ (𝟙_ C))
    simp only [id_tensorHom, whiskerLeft_id, Category.id_comp]
    exact (tensorEndIso h).hom.naturality f)

/-- Lift a section of evaluation at the unit to the free-module comparison. -/
def freeSectionIso (S : C ⥤ E) (a : S ⋙ actionRight E (𝟙_ C) ≅ 𝟭 C) :
    S ⋙ (rightModuleMonad (endAlgebra (h (𝟙_ C))).X).free ≅ comparison h :=
  Functor.isoWhiskerLeft S (freeOrbitIso h) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight a _ ≪≫ Functor.leftUnitor _

variable (ex : IsExactModuleAction E C) (J : C × C ⥤ E)
  (e : J ⋙ actionRight E (𝟙_ C) ≅ tensor C)

/-- Acting by `V ⊠ 1` on the unit returns `V`. -/
def leftSection : (Prod.sectL C (𝟙_ C) ⋙ J) ⋙ actionRight E (𝟙_ C) ≅ 𝟭 C :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫
    NatIso.ofComponents (fun V => ρ_ V) (by
      intro X Y f
      change (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ _ = _ ≫ f
      rw [tensorHom_id, rightUnitor_naturality])

/-- Acting by `1 ⊠ V` on the unit returns `V`. -/
def rightSection : (Prod.sectR (𝟙_ C) C ⋙ J) ⋙ actionRight E (𝟙_ C) ≅ 𝟭 C :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫
    NatIso.ofComponents (fun V => λ_ V) (by
      intro X Y f
      change (𝟙 (𝟙_ C) ⊗ₘ f) ≫ _ = _ ≫ f
      rw [id_tensorHom, leftUnitor_naturality])

/-- First functor of Proposition 7.18.5(a). -/
abbrev freeLeft : C ⥤ Modules h :=
  (Prod.sectL C (𝟙_ C) ⋙ J) ⋙ (rightModuleMonad (endAlgebra (h (𝟙_ C))).X).free

/-- Second functor of Proposition 7.18.5(a). -/
abbrev freeRight : C ⥤ Modules h :=
  (Prod.sectR (𝟙_ C) C ⋙ J) ⋙ (rightModuleMonad (endAlgebra (h (𝟙_ C))).X).free

/-- EGNO 7.18.5(a), first internal Hom formula. -/
def freeLeftIso : freeLeft h J ≅ comparison h := freeSectionIso h _ (leftSection J e)

/-- EGNO 7.18.5(a), second internal Hom formula. -/
def freeRightIso : freeRight h J ≅ comparison h := freeSectionIso h _ (rightSection J e)

/-- Equation (7.55), constructed before choosing any quasi-inverse. -/
def ρ : freeLeft h J ≅ freeRight h J := freeLeftIso h J e ≪≫ (freeRightIso h J e).symm

/-- EGNO 7.10.1 applies since the unit generates by translates. -/
def comparisonEquivalence : C ≌ Modules h := by
  let := preservesFiniteColimits_of_exactAction h ex
  let : (comparison h).IsEquivalence :=
    (reconstructionOfGenerator h (fun V =>
      ⟨_, ((leftSection J e).app V).hom, inferInstance⟩)).isEquivalence
  exact (comparison h).asEquivalence

/-- Linearity follows from the orbit adjunction, independently of the section. -/
theorem comparison_linear : (comparison h).Linear k := by
  have lin := ModuleAdjunction.rightAdjoint_kLinear k (actionAdjunction h)
  constructor
  intro X Y f r
  apply Monad.Algebra.Hom.ext
  exact (functor h).map_smul r f

end CatLib.HopfBimodule
