/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:57:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionRelativeCenter
public import CatLib.TensorCategory.Module.CentralFamilies
public import CatLib.TensorCategory.Module.DoubleDualAction

/-! # The central action on a module dual

For a central object `Z`, translation `m ↦ Z ⊙ m` is a module functor. A
second crossing with every equivariant endofunctor `P` is supplied by its
own lineator `Z ⊙ P(m) ≅ P(Z ⊙ m)`. This is the central action of EGNO,
*Tensor Categories*, §7.13.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]

/-- In a rigid category each translation preserves finite colimits.
Use this as a local instance for the central action on module categories. -/
theorem actionLeft_preservesFiniteColimits [RigidCategory C] (X : C) :
    PreservesFiniteColimits (actionLeft M X) :=
  (actionLeft_exact X).2

namespace ModuleFunctor

/-- Translation by `Z ∈ Z(C)` is an equivariant endofunctor of any `C`-module category. -/
def centralTranslation (Z : Center C) : ModuleFunctor C M M :=
  (RelativeHalfBraiding.ofTensorFunctor (curriedActionMop C M) Z).moduleFunctor

theorem centralTranslation_lineator (Z : Center C) (X : C) (m : M) :
    μₗ (centralTranslation Z).toFunctor X m = (centralActionIso Z X m).inv := rfl

/-- Crossing an equivariant functor with a central translation has
components `Z ⊙ P(m) ≅ P(Z ⊙ m)`. -/
def centralTranslationCrossing {N : Type*} [Category* N] [MonoidalLeftAction C N]
    (Z : Center C) (P : ModuleFunctor C M N) :
    P.comp (centralTranslation Z) ≅ (centralTranslation Z).comp P := by
  let e : (P.comp (centralTranslation Z)).toFunctor ≅ ((centralTranslation Z).comp P).toFunctor :=
    NatIso.ofComponents (fun m => μₗIso P.toFunctor Z.1 m) (fun f => μₗ_naturality_right P.toFunctor Z.1 f)
  have h : IsModuleNatTrans C e.hom := by
    intro X m
    change ((centralActionIso Z X (P.toFunctor.obj m)).inv ≫ Z.1 ⊴ₗ μₗ P.toFunctor X m) ≫
        μₗ P.toFunctor Z.1 (X ⊙ₗ m) =
      X ⊴ₗ μₗ P.toFunctor Z.1 m ≫ μₗ P.toFunctor X (Z.1 ⊙ₗ m) ≫ P.toFunctor.map (centralActionIso Z X m).inv
    apply (cancel_epi (centralActionIso Z X (P.toFunctor.obj m)).hom).mp
    apply (cancel_mono (P.toFunctor.map (centralActionIso Z X m).hom)).mp
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_map, Category.comp_id] using
      (centralActionIso_lineator Z X P.toFunctor m).symm
  exact ModuleFunctor.isoMk e h (IsModuleNatTrans.inv (C := C) e h)

end ModuleFunctor

namespace DualModuleCategory
variable (k : Type*) [Field k] [Abelian M] [Linear k M]
variable [∀ X : C, (actionLeft M X).Linear k] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
local notation "D" => DualModuleCategory C M k

/-- In the dual tensor category, `Z` acts by the right-exact linear
module functor `m ↦ Z ⊙ m`. -/
def centralActionObj (Z : Center C) : D :=
  mop ⟨ModuleFunctor.centralTranslation Z, inferInstanceAs (PreservesFiniteColimits (actionLeft M Z.1)),
    inferInstanceAs ((actionLeft M Z.1).Linear k)⟩

/-- The central translation crosses every `P ∈ C*_M` by the lineator of `P`. -/
def centralActionHalfBraiding (Z : Center C) : HalfBraiding (centralActionObj (M := M) k Z) where
  β P := (ObjectProperty.isoMk _ (ModuleFunctor.centralTranslationCrossing Z P.unmop.obj)).mop
  naturality {P Q} f := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (f.unmop.hom.comm Z.1 m).symm
  monoidal P Q := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change _ ≫ _ = 𝟙 _ ≫ μₗ P.unmop.obj.toFunctor Z.1 _ ≫ 𝟙 _ ≫
      P.unmop.obj.toFunctor.map (μₗ Q.unmop.obj.toFunctor Z.1 m) ≫ 𝟙 _
    simp

variable (C M)
/-- The central action functor `Z(C) → Z(C*_M)` sends a central map `f`
to the equivariant transformation with components `f ⊙ id_m`. -/
def centerAction : Center C ⥤ Center D where
  obj Z := ⟨centralActionObj k Z, centralActionHalfBraiding k Z⟩
  map {Z W} f := {
    f := (ObjectProperty.homMk (show ModuleFunctor.centralTranslation (M := M) Z ⟶
        ModuleFunctor.centralTranslation W from ⟨(curriedAction C M).map f.f, fun X m => by
      have eq := congrArg (fun t => t.unmop.app m) (((RelativeCenter.push (curriedActionMop C M)).map f).comm X)
      change f.f ⊵ₗ _ ≫ (centralActionIso W X m).hom = (centralActionIso Z X m).hom ≫ X ⊴ₗ (f.f ⊵ₗ m) at eq
      change (centralActionIso Z X m).inv ≫ f.f ⊵ₗ (X ⊙ₗ m) = X ⊴ₗ (f.f ⊵ₗ m) ≫ (centralActionIso W X m).inv
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using
        (centralActionIso Z X m).inv ≫= eq =≫ (centralActionIso W X m).inv⟩)).mop
    comm P := by
      apply Quiver.Hom.unmop_inj
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      exact μₗ_naturality_left P.unmop.obj.toFunctor f.f m }
  map_id Z := by
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact (curriedAction C M).map_id Z.1
  map_comp {Z W T} f g := by
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact (curriedAction C M).map_comp f.f g.f

end DualModuleCategory
end CatLib
