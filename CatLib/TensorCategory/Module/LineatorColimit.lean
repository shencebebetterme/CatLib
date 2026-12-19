/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:08:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.LineatorTransport
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-! # Pointwise colimits of strong module functors -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor.Pointwise
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C M N J : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Category* N] [Category* J]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [HasColimitsOfShape J N] [∀ X : C, PreservesColimitsOfShape J (actionLeft N X)]
    {D : J ⥤ ModuleFunctor C M N} {s : Cocone (D ⋙ forget)}
    (h : IsColimit s)
local notation "E" => evaluation M N

abbrev leg (s : Cocone (D ⋙ forget)) (j : J) : (D.obj j).toFunctor ⟶ s.pt := s.ι.app j

/-- The comparison of two pointwise colimits induced by the diagram of lineators. -/
def line (X : C) (m : M) : X ⊙ₗ s.pt.obj m ≅ s.pt.obj (X ⊙ₗ m) :=
  IsColimit.coconePointsIsoOfNatIso
    (isColimitOfPreserves (actionLeft N X) (isColimitOfPreserves ((E).obj m) h))
    (isColimitOfPreserves ((E).obj (X ⊙ₗ m)) h)
    (NatIso.ofComponents (fun j => asIso (μₗ (D.obj j).toFunctor X m))
      (fun f => ((D.map f).comm X m).symm))

@[reassoc] theorem line_fac (X : C) (m : M) (j : J) :
    X ⊴ₗ (leg s j).app m ≫ (line h X m).hom =
      μₗ (D.obj j).toFunctor X m ≫ (leg s j).app (X ⊙ₗ m) :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom
    (isColimitOfPreserves (actionLeft N X) (isColimitOfPreserves ((E).obj m) h))
    (isColimitOfPreserves ((E).obj (X ⊙ₗ m)) h)
    (NatIso.ofComponents (fun j => asIso (μₗ (D.obj j).toFunctor X m))
      (fun f => ((D.map f).comm X m).symm)) j

include h in
theorem ext_act (X : C) (m : M) {Z : N} {f g : X ⊙ₗ s.pt.obj m ⟶ Z}
    (w : ∀ j, X ⊴ₗ (leg s j).app m ≫ f = X ⊴ₗ (leg s j).app m ≫ g) : f = g :=
  (isColimitOfPreserves (actionLeft N X) (isColimitOfPreserves ((E).obj m) h)).hom_ext w

/-- Colimits preserved by each action functor inherit a strong lineator. -/
@[instance_reducible] def structureOnPoint : s.pt.LeftLinear C := by
  letI : s.pt.LaxLeftLinear C := {
    μₗ X m := (line h X m).hom
    μₗ_naturality_left := by
      intro X Y f m
      apply ext_act h
      intro j
      rw [action_exchange_assoc,line_fac,line_fac_assoc,μₗ_naturality_left_assoc,
        (leg s j).naturality]
    μₗ_naturality_right := by
      intro X m n f
      apply ext_act h
      intro j
      rw [← actionHomRight_comp_assoc,← (leg s j).naturality, actionHomRight_comp,
        Category.assoc,line_fac,line_fac_assoc,μₗ_naturality_right_assoc,
        (leg s j).naturality]
    μₗ_associativity := by
      intro X Y m
      apply ext_act h
      intro j
      rw [line_fac_assoc,← (leg s j).naturality,← Category.assoc,μₗ_associativity,
        tensor_actionHomRight_assoc,Iso.inv_hom_id_assoc,← actionHomRight_comp_assoc,line_fac,
        actionHomRight_comp]
      simp only [Category.assoc,line_fac]
    μₗ_unitality := by
      intro m
      apply ext_act h
      intro j
      rw [line_fac_assoc,← (leg s j).naturality,← Category.assoc,← μₗ_unitality,
        actionUnitIso_hom_naturality] }
  letI (X : C) (m : M) : IsIso (μₗ s.pt X m) := (line h X m).isIso_hom
  exact ModuleInternalHom.leftLinearOfIsIso s.pt

end CatLib.ModuleFunctor.Pointwise
