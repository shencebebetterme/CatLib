/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:01:06 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Tests

/-! # Tensor action constraints in functional coordinates -/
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

namespace Tests
variable (d : Tests k H D)

/-- The tensor comparison at any parameter, tested on a functional. -/
def evaluate (X Y : D) (p : Module.Dual k V.V) :
    V ⊙ₗ (X ⊗ Y) ⟶ ((A) ⊙ₗ X) ⊗ ((A) ⊙ₗ Y) :=
  bind p ⊵ₗ (X ⊗ Y) ≫ d.pair X Y

theorem evaluate_param (X Y : D) (f : V ⟶ W) (p : Module.Dual k W.V) :
    f ⊵ₗ (X ⊗ Y) ≫ d.evaluate X Y p = d.evaluate X Y (p.comp f.hom.hom) := by
  rw [evaluate,evaluate,← comp_actionHomLeft_assoc,bind_comp]

theorem evaluate_left (X Y : D) (p : Module.Dual k V.V) (h : H) :
    d.evaluate X Y (p.comp (V.ρ h)) =
      d.evaluate X Y p ≫ (point (k := k) h ⊵ₗ X) ▷ ((A) ⊙ₗ Y) := by
  have e : bind p ≫ point (k := k) h = bind (p.comp (V.ρ h)) := by
    rw [point,bind_comp]
    congr 1
    apply LinearMap.ext
    intro v
    change (c) ((A).ρ h ((bind p).hom.hom v)) = p (V.ρ h v)
    rw [← (bind p).comm,value]
  rw [evaluate,← e,comp_actionHomLeft,assoc,d.first,evaluate,assoc]

theorem evaluate_right (X Y : D) (p : Module.Dual k V.V) (h : H) :
    d.evaluate X Y (p.comp (V.ρ h)) =
      d.evaluate X Y p ≫ ((A) ⊙ₗ X) ◁ (point (k := k) h ⊵ₗ Y) := by
  have e := d.evaluate_left X Y p h
  simpa only [evaluate,assoc,← d.first,← d.second] using e

/-- The tensor comparison represents simultaneous equivariance. The unit
and product diagrams are equations after evaluation on arbitrary functionals. -/
structure Coherent : Prop where
  diagonal (V : FiniteModuleRep k H) (X Y Z : D)
      (f : Module.Dual k V.V →ₗ[k] (Z ⟶ ((A) ⊙ₗ X) ⊗ ((A) ⊙ₗ Y)))
      (l : ∀ h p, f (p.comp (V.ρ h)) = f p ≫ (point (k := k) h ⊵ₗ X) ▷ ((A) ⊙ₗ Y))
      (r : ∀ h p, f (p.comp (V.ρ h)) = f p ≫ ((A) ⊙ₗ X) ◁ (point (k := k) h ⊵ₗ Y)) :
    ∃! g : Z ⟶ V ⊙ₗ (X ⊗ Y), ∀ p, g ≫ d.evaluate X Y p = f p
  tensor_unit (X Y : D) :
    (λₗ[FiniteModuleRep k H] (X ⊗ Y)).inv ≫ d.evaluate X Y (unitFunctional k H) =
      (M).η.app X ⊗ₘ (M).η.app Y
  tensor_mul (X Y : D) (V W : FiniteModuleRep k H)
      (p : Module.Dual k V.V) (q : Module.Dual k W.V) :
    (αₗ V W (X ⊗ Y)).inv ≫ d.evaluate X Y (tensorFunctional p q) =
      V ⊴ₗ d.evaluate X Y q ≫ d.evaluate ((M).obj X) ((M).obj Y) p ≫
        ((M).μ.app X ⊗ₘ (M).μ.app Y)
  single_unit : (λₗ[FiniteModuleRep k H] (𝟙_ D)).inv ≫
      d.single (𝟙_ _) (unitFunctional k H) = 𝟙 _
  single_mul (V W : FiniteModuleRep k H) (p : Module.Dual k V.V) (q : Module.Dual k W.V) :
    (αₗ V W (𝟙_ D)).inv ≫ d.single (V ⊗ W) (tensorFunctional p q) =
      V ⊴ₗ d.single W q ≫ d.single V p

end Tests

end Recognition
end CatLib.SchemeAction