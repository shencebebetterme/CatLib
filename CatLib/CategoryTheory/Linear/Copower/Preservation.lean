/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:26:19 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Copower.Lineator
public import CatLib.CategoryTheory.Abelian.Endomorphisms.Regular
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # Cocontinuous linear functors preserve the action by modules

Both sides of the comparison preserve colimits in the module argument.
Hence its value at the regular module already decides invertibility.
-/

@[expose] public section
noncomputable section
namespace CatLib.Copower
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
open MonoidalCategory
open scoped ModuleCat TensorProduct
variable {k : Type u} [CommRing k] {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C]
  {V W Z : ModuleCat.{u} k} {X Y Y' : C}
open MonoidalLeftAction
local notation "A" => ModuleCat k
local notation "K" => 𝟙_ (ModuleCat k)
variable [MonoidalLeftAction (ModuleCat.{u} k) C] (p : Generators k C)
variable {D : Type w} [Category.{u} D] [Abelian D] [Linear k D]
  [MonoidalLeftAction (ModuleCat.{u} k) D] (q : Generators k D)
  (H : C ⥤ D) [H.Additive] [H.Linear k]

theorem comparison_isIso (V : ModuleCat.{u} k) (X : C)
    [PreservesColimitsOfSize.{u,u} (actionRight (ModuleCat k) X ⋙ H)] :
    IsIso (comparison p q H V X) := by
  have := additive p X
  have := additive q (H.obj X)
  have := preserves q (H.obj X)
  have : IsIso ((comparisonNat p q H X).app (ModuleCat.of k k)) :=
    comparison_unit_iso p q H X
  have := Endomorphisms.isIso_of_regular (comparisonNat p q H X)
  exact inferInstanceAs (IsIso ((comparisonNat p q H X).app V))

variable [PreservesColimitsOfSize.{u,u} H]

/-- The module functor between the given copower actions. -/
@[instance_reducible]
def leftLinear : H.LeftLinear (A) := by
  letI := lax p q H
  have (V : ModuleCat.{u} k) (X : C) : IsIso (Functor.LaxLeftLinear.μₗ H V X) := by
    have := preserves p X
    exact comparison_isIso p q H V X
  exact ModuleInternalHom.leftLinearOfIsIso H

theorem leftLinear_apply (V : ModuleCat.{u} k) (X : C) (v : V) :
    letI := leftLinear p q H
    q.ι V (H.obj X) v ≫ Functor.LaxLeftLinear.μₗ H V X = H.map (p.ι V X v) :=
  at_point p q H v X

variable (J : C ⥤ D) [J.Additive] [J.Linear k] [PreservesColimitsOfSize.{u,u} J]

/-- Every natural transformation respects the canonical comparisons. -/
theorem module_transformation (t : H ⟶ J) :
    letI := leftLinear p q H
    letI := leftLinear p q J
    IsModuleNatTrans (A) t := by
  intro V X
  apply ext q
  intro v
  change q.ι V _ v ≫ comparison p q H V X ≫ t.app _ =
    q.ι V _ v ≫ V ⊴ₗ t.app X ≫ comparison p q J V X
  rw [at_point_assoc, q.right_assoc, at_point, t.naturality]

end CatLib.Copower
