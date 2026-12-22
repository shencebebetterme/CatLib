/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:55:09 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Projections

/-! # The diagonal and the unit on the cofree parameter -/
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

def point (h : H) : cofree k H ⟶ cofree k H :=
  bind ((c).comp ((A).ρ h))

theorem point_apply (h : H) (p : Module.Dual k H) : (c) ((point (k := k) h).hom.hom p) = p h := by
  rw [point,value]
  change p (1 * h) = p h
  rw [one_mul]

/-- The parts of the tensor and unit comparisons used in recognition.
Only the cofree parameter is needed on a tensor product. The map into the
two independent actions has equal left and right H coordinates. -/
structure Tests (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (D : Type*) [Category.{u} D] [TensorCategory k D]
    [MonoidalLeftAction (FiniteModuleRep k H) D] where
  pair (X Y : D) : (cofree k H) ⊙ₗ (X ⊗ Y) ⟶ ((cofree k H) ⊙ₗ X) ⊗ ((cofree k H) ⊙ₗ Y)
  natural {X Y Z W : D} (f : X ⟶ Z) (g : Y ⟶ W) :
    (cofree k H) ⊴ₗ (f ⊗ₘ g) ≫ pair Z W =
      pair X Y ≫ ((cofree k H) ⊴ₗ f ⊗ₘ (cofree k H) ⊴ₗ g)
  first (h : H) (X Y : D) :
    point (k := k) h ⊵ₗ (X ⊗ Y) ≫ pair X Y =
      pair X Y ≫ (point (k := k) h ⊵ₗ X) ▷ ((cofree k H) ⊙ₗ Y)
  second (h : H) (X Y : D) :
    point (k := k) h ⊵ₗ (X ⊗ Y) ≫ pair X Y =
      pair X Y ≫ ((cofree k H) ⊙ₗ X) ◁ (point (k := k) h ⊵ₗ Y)
  single (V : FiniteModuleRep k H) : Module.Dual k V.V →ₗ[k] (V ⊙ₗ 𝟙_ D ⟶ 𝟙_ D)
  reindex {V W : FiniteModuleRep k H} (f : V ⟶ W) (p : Module.Dual k W.V) :
    f ⊵ₗ 𝟙_ D ≫ single W p = single V (p.comp f.hom.hom)
  universal (V : FiniteModuleRep k H) (Y : D) (b : Module.Dual k V.V →ₗ[k] (Y ⟶ 𝟙_ D)) :
    ∃! f : Y ⟶ V ⊙ₗ 𝟙_ D, ∀ p, f ≫ single V p = b p

namespace Tests
variable (d : Tests k H D)

abbrev counit : (M).obj (𝟙_ D) ⟶ 𝟙_ D := d.single (A) (c)

theorem all (x : (M).obj (𝟙_ D) ⟶ 𝟙_ D) :
    ∃ h : H, point (k := k) h ⊵ₗ 𝟙_ D ≫ d.counit = x := by
  obtain ⟨p,rfl⟩ := projections (d.single (A)) (d.universal (A)) x
  obtain ⟨h,rfl⟩ := (Module.evalEquiv k H).surjective p
  refine ⟨h,?_⟩
  rw [counit,d.reindex,show (c).comp (point (k := k) h).hom.hom =
    (Module.evalEquiv k H) h from LinearMap.ext (point_apply h)]

end Tests

end Recognition
end CatLib.SchemeAction