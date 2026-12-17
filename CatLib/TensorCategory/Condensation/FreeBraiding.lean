/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:03:13 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.FreeTensor
public import CatLib.TensorCategory.Condensation.LocalBraiding

/-! # Braiding on free local modules

The braiding between free local modules lifts the braiding on their
generators. Both maps send `x ⊗ y` to its crossing followed by the two
free-module units and the balanced quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory BraidedCategory Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local notation "T" => rightModuleMonad A

/-- The inverse free tensorator sends the free generator on `X ⊗ Y` to
`q_{FX,FY} ∘ (η_X ⊗ η_Y)`. -/
@[reassoc] theorem unit_freeCotensorator (X Y : C) :
    (T).η.app (X ⊗ Y) ≫ (Functor.OplaxMonoidal.δ (T).free X Y).f =
      ((T).η.app X ⊗ₘ (T).η.app Y) ≫ tensorQuotient ((T).free.obj X) ((T).free.obj Y) := by
  let := (T).adj.leftAdjointOplaxMonoidal
  have h := ((T).adj.homEquiv (X ⊗ Y) ((T).free.obj X ⊗ (T).free.obj Y)).apply_symm_apply
    (((T).adj.unit.app X ⊗ₘ (T).adj.unit.app Y) ≫ Functor.LaxMonoidal.μ (T).forget _ _)
  have un (Z : C) : (T).adj.unit.app Z = (T).η.app Z := Category.comp_id _
  change (T).η.app (X ⊗ Y) ≫ (Functor.OplaxMonoidal.δ (T).free X Y).f = _
  conv_rhs => rw [← un, ← un, ← forget_tensorator]
  have gen (p : (T).free.obj (X ⊗ Y) ⟶ (T).free.obj X ⊗ (T).free.obj Y) :
      (T).adj.homEquiv _ _ p = (T).η.app (X ⊗ Y) ≫ p.f := by
    simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
  rw [← gen]
  exact h

/-- The mixed crossing of a free local module `FX` with any free module `FY`
is the image of `c_{X,Y}` under the free tensorators. -/
theorem freeCotensorator_crossing (X Y : C) (loc : IsLocalModule A ((T).free.obj X)) :
    Functor.OplaxMonoidal.δ (T).free X Y ≫ localCrossing ((T).free.obj X) ((T).free.obj Y) loc =
      (T).free.map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ (T).free Y X := by
  apply ((T).adj.homEquiv _ _).injective
  simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk, Monad.Algebra.comp_f]
  rw [unit_freeCotensorator_assoc, tensorQuotient_localCrossing]
  change _ = (T).η.app _ ≫ (T).map (β_ X Y).hom ≫ _
  rw [← (T).η.naturality_assoc, unit_freeCotensorator]
  exact braiding_naturality_assoc _ _ _

end CatLib.RightModules
