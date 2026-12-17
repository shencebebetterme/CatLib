/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:35:38 +08:00
-/
module

public import CatLib.FusionCategory.Morita.TwistedTranslations
public import CatLib.FusionCategory.Finiteness.InnerGram
public import CatLib.FusionCategory.SemisimpleDual
public import CatLib.TensorCategory.Module.DualLinearAction

/-! # Integral Hom Gram matrices of twisted bimodule functors

An inner inverse is first chosen on the double dual. Averaging its
conjugates through the left lineators gives a simultaneous inner inverse.
The Gram factorization thus applies without choosing splittings inside
the category of bimodule functors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits DualModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

theorem multifusion_inner {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {X Y : A} (f : X ⟶ Y) : ∃ g, f ≫ g ≫ f = f := by
  let I := Abelian.image f
  let p := Abelian.factorThruImage f
  let i := Abelian.image.ι f
  let : Projective I := projective_of_semisimple (IsMultifusionCategory.semisimple (k := ℂ)) _
  let : Injective I := injective_of_projective I
  let a := Projective.factorThru (𝟙 I) p
  let b := Injective.factorThru (𝟙 I) i
  have h : i ≫ b = 𝟙 I := Injective.comp_factorThru ..
  have t : a ≫ p = 𝟙 I := Projective.factorThru_comp ..
  have e : p ≫ i = f := Abelian.image.fac f
  refine ⟨b ≫ a, ?_⟩
  rw [← e, Category.assoc, Category.assoc, reassoc_of% t, reassoc_of% h, Category.id_comp]

namespace SemisimpleModuleModel.Twisted
variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (F : C ⥤ C) [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]
    (M : SemisimpleModuleModel.{0} ℂ C) [FiniteAbelianCategory ℂ M.carrier]
local notation "R" => RightExactModuleFunctor C M.carrier M.carrier ℂ
local notation "D" => DualModuleCategory C M.carrier ℂ
local notation "N" => SemisimpleModuleModel.carrier (M.restrict F)
local notation "K" => DualModuleCategory D M.carrier ℂ
local notation "J" => doubleDualAction ℂ C M.carrier
local notation "B" => BimoduleFunctor C R M.carrier N
attribute [local instance] right bimodule

local instance rightAdditive (T : R) : (MonoidalRightAction.actionRight N T).Additive :=
  evaluationRight_additive ℂ C M.carrier T

local instance rightLinear (T : R) : (MonoidalRightAction.actionRight N T).Linear ℂ :=
  evaluationRight_linear ℂ C M.carrier T

/-- One factorization, simultaneously for all the chosen objects. -/
theorem gram {ι : Type*} [Fintype ι] (Z : ι → B) :
    ∃ (n : ℕ) (P : ι → Fin n → ℕ), ∀ i j,
      Module.finrank ℂ (Z i ⟶ Z j) = ∑ t, P i t * P j t := by
  let (m : M.carrier) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let := M.nonzero
  let := fusion ℂ M.semisimple M.indecomposable
  let := (fusion ℂ M.semisimple M.indecomposable).rigid
  have ex : IsExactModuleAction C M.carrier := fun _ _ _ => projective_of_semisimple M.semisimple _
  let := linearModuleCategory ℂ ex
  let := multifusion (C := D) ℂ M.semisimple
  let := (multifusion (C := D) ℂ M.semisimple).rigid
  let (T U : B) : FiniteDimensional ℂ (T ⟶ U) := by
    let t : (T ⟶ U) →ₗ[ℂ] (obj T ⟶ obj U) :=
      { toFun := map, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective t fun _ _ e => BimoduleFunctor.Hom.ext
      (congrArg (fun u => u.unmop.hom.hom) e)
  refine hom_gram_of_inner ℂ ?_ Z
  intro T U f
  obtain ⟨g,eq⟩ := multifusion_inner (map f)
  obtain ⟨v,h,t⟩ := TwistedHalfBraiding.equivariant_inner ℂ (comm f) g eq
  exact ⟨lift v h, BimoduleFunctor.Hom.ext (congrArg (fun u => u.unmop.hom.hom) t)⟩

end SemisimpleModuleModel.Twisted
end CatLib
