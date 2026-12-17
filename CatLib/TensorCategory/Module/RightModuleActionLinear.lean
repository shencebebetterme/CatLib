/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:36:05 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteModules
public import CatLib.TensorCategory.Module.RightModuleTransport
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints

/-! # The linear action on categories of right modules

The action `(X,P) ↦ X ⊗ P` is linear in both variables. Over a rigid
abelian tensor category both partial functors preserve finite colimits.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  {A : C} [MonObj A]
local notation "RMod" => RightModules A

instance (X : C) : (actionLeft RMod X).Additive where
  map_add {Y Z f g} := by
    apply Monad.Algebra.Hom.ext
    change 𝟙 X ⊗ₘ (f.f + g.f) = (𝟙 X ⊗ₘ f.f) + (𝟙 X ⊗ₘ g.f)
    simp

/-- Acting on a fixed right module sends f + g to (f ⊗ id) + (g ⊗ id). -/
instance (m : RMod) : (actionRight C m).Additive where
  map_add {X Y f g} := Monad.Algebra.Hom.ext (by
    change (f + g) ⊗ₘ 𝟙 m.A = (f ⊗ₘ 𝟙 m.A) + (g ⊗ₘ 𝟙 m.A)
    simp)

variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]

instance (X : C) : (actionLeft RMod X).Linear k where
  map_smul {Y Z} f r := by
    apply Monad.Algebra.Hom.ext
    change 𝟙 X ⊗ₘ (r • f.f) = r • (𝟙 X ⊗ₘ f.f)
    simp

instance (P : RMod) : (actionRight C P).Linear k where
  map_smul f r := by
    apply Monad.Algebra.Hom.ext
    change (r • f) ⊗ₘ 𝟙 P.A = r • (f ⊗ₘ 𝟙 P.A)
    simp

section Transport
open scoped CategoryTheory.Obj
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [Linear k D] [MonoidalLinear k D] (F : C ⥤ D) [F.LaxMonoidal]

instance [F.Additive] : (mapAlgebra F A).Additive where
  map_add {_ _} f g := Monad.Algebra.Hom.ext (F.map_add (f := f.f) (g := g.f))

instance [F.Linear k] : (mapAlgebra F A).Linear k where
  map_smul f r := Monad.Algebra.Hom.ext (F.map_smul r f.f)
end Transport

variable [RigidCategory C]

instance (X : C) : PreservesFiniteColimits (actionLeft RMod X) := (actionLeft_exact X).2

instance (P : RMod) : PreservesFiniteColimits (actionRight C P) := by
  let U := (rightModuleMonad A).forget
  let e : tensorRight P.A ≅ actionRight C P ⋙ U := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change f ▷ P.A ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊗ₘ 𝟙 P.A)
    simp)
  let : PreservesFiniteColimits (actionRight C P ⋙ U) := preservesFiniteColimits_of_natIso e
  exact preservesFiniteColimits_of_reflects_of_preserves _ U

end CatLib.RightModules
