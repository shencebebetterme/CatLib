/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:35:31 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.AugmentedComparison
public import CatLib.TensorCategory.Condensation.Extensions

/-! # Character compatibility as the balancing relation

For an algebra map out of an extension, the coequalizer relation for
scalar extension is equivalent to restricting to the given character.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {D : Type*} [Category* D] [MonoidalCategory D]

/-- A map between monoid objects is multiplicative and unital if it has
these properties after an epimorphism that remains epic on tensor squares. -/
theorem isMonHom_of_epi {X Y Z : D} [MonObj X] [MonObj Y] [MonObj Z]
    (q : X ⟶ Y) [IsMonHom q] [Epi (q ⊗ₘ q)] (f : Y ⟶ Z)
    (g : X ⟶ Z) [IsMonHom g] (e : q ≫ f = g) : IsMonHom f where
  one_hom := by rw [← IsMonHom.one_hom q,Category.assoc,e,IsMonHom.one_hom]
  mul_hom := by
    rw [← cancel_epi (q ⊗ₘ q),← IsMonHom.mul_hom_assoc, tensorHom_comp_tensorHom_assoc, e,
      IsMonHom.mul_hom]

namespace RightModuleObject

/-- A right module map between two regular modules with restricted scalars
is determined at the algebra unit. -/
theorem regular_balance_iff {X Y Z : D} [MonObj Y] [MonObj Z]
    (u : X ⟶ Y) (χ : X ⟶ 𝟙_ D) (f : Y ⟶ Z) [IsMonHom f] :
    (Y ◁ u ≫ μ[Y]) ≫ f = (Y ◁ χ ≫ (ρ_ Y).hom) ≫ f ↔ u ≫ f = χ ≫ η[Z] := by
  have scalar : f ▷ X ≫ Z ◁ (χ ≫ η[Z]) ≫ μ[Z] = (Y ◁ χ ≫ (ρ_ Y).hom) ≫ f := by
    rw [whiskerLeft_comp,Category.assoc,MonObj.mul_one,← whisker_exchange_assoc,
      rightUnitor_naturality,Category.assoc]
  rw [← regular_map u (u ≫ f) f rfl,← scalar]
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have w (a : X ⟶ Z) :
      η[Y] ▷ X ≫ f ▷ X ≫ Z ◁ a ≫ μ[Z] = (λ_ X).hom ≫ a := by
    rw [← comp_whiskerRight_assoc,IsMonHom.one_hom,← whisker_exchange_assoc,
      MonObj.one_mul,leftUnitor_naturality]
  exact (cancel_epi (λ_ X).hom).mp ((w _).symm.trans
    ((congrArg (η[Y] ▷ X ≫ ·) h).trans (w _)))

end RightModuleObject

namespace RightModules
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (F : C ⥤ D) [F.Monoidal] {A B : C} [MonObj A] [MonObj B] [IsCommMonObj B]
    (u : A ⟶ B) [IsMonHom u] (χ : F.mapMon.obj (Mon.mk A) ⟶ Mon.trivial D)

local notation "t" => augmentedMonadAction F (Mon.mk A) χ
local notation "M" => LocalModules.ofExtension u

/-- Balancing is equivalent to agreement on the original algebra. -/
theorem extension_balance_iff {Z : Mon D} (f : F.mapMon.obj (Mon.mk B) ⟶ Z) :
    F.map (M).obj.a ≫ f.hom = (t).act.app B ≫ f.hom ↔
      F.map u ≫ f.hom = χ.hom ≫ η[Z.X] := by
  erw [image_balance_iff F (Mon.mk A) χ (M).obj f.hom,scalarAction_app]
  have act : ((laxImage F (Mon.mk A)).obj (M).obj).a =
      F.obj B ◁ F.map u ≫ μ[(F.mapMon.obj (Mon.mk B)).X] := by
    change Functor.LaxMonoidal.μ F B A ≫ F.map (B ◁ u ≫ μ[B]) =
      F.obj B ◁ F.map u ≫ Functor.LaxMonoidal.μ F B B ≫ F.map μ[B]
    rw [Functor.LaxMonoidal.μ_natural_right_assoc,F.map_comp]
  erw [act]
  exact RightModuleObject.regular_balance_iff (F.map u) χ.hom f.hom

end RightModules
end CatLib
