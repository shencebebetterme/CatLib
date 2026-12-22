/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:04:20 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Coherence
public import CatLib.TensorCategory.SchemeAction.Recognition.Free

/-! # Equivariance on every finite parameter from the cofree test -/
@[expose] public section
noncomputable section
namespace CatLib.SchemeAction
open CategoryTheory MonoidalCategory Category Limits
open scoped TensorProduct
open FiniteModuleRep Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace Recognition
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {V W : FiniteModuleRep k H}
local notation "A" => cofree k H
local notation "c" => cofreeCounit k H
open MonoidalLeftAction Bimonad.Cross Functor.OplaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] algebra
variable {C D : Type*} [Category.{u} C] [Category.{u} D] [MonoidalCategory C]
  [TensorCategory k D] [MonoidalLeftAction (FiniteModuleRep k H) D]
  {F : C ⥤ D} [F.Monoidal] {L : D ⥤ C}
local notation "M" => leftActionMonad D (cofree k H)
open scoped Bimonad

theorem Tests.evaluate_map (d : Tests k H D) {X Y Z U : D} (f : X ⟶ Z) (g : Y ⟶ U)
    (p : Module.Dual k V.V) :
    V ⊴ₗ (f ⊗ₘ g) ≫ d.evaluate Z U p =
      d.evaluate X Y p ≫ ((A) ⊴ₗ f ⊗ₘ (A) ⊴ₗ g) := by
  rw [Tests.evaluate,Tests.evaluate,action_exchange_assoc,d.natural,assoc]

namespace Preserves
variable {r : Lift k H F} {d : Tests k H D} (m : Preserves r d)
include m

theorem equivariant_tensor (X Y : C) (p : Module.Dual k V.V) :
    (r.obj (X ⊗ Y)).α V p ≫ δ F X Y = V ⊴ₗ δ F X Y ≫
      d.evaluate (F.obj X) (F.obj Y) p ≫ (r.component X ⊗ₘ r.component Y) := by
  rw [← (r.obj _).formula,assoc,Tests.evaluate,assoc,action_exchange_assoc]
  exact congrArg (bind p ⊵ₗ F.obj (X ⊗ Y) ≫ ·) (m.tensor X Y)

theorem equivariant_unit (p : Module.Dual k V.V) :
    (r.obj (𝟙_ C)).α V p ≫ η F = V ⊴ₗ η F ≫ d.single V p := by
  have e : bind p ⊵ₗ 𝟙_ D ≫ d.counit = d.single V p := by
    rw [Tests.counit,d.reindex,show (c).comp (bind p).hom.hom = p from LinearMap.ext (value p)]
  rw [← (r.obj _).formula,assoc,← e,action_exchange_assoc]
  exact congrArg (bind p ⊵ₗ F.obj (𝟙_ C) ≫ ·) m.unit

end Preserves

end Recognition
end CatLib.SchemeAction