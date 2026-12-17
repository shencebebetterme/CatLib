/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:39:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SchurTransport
public import CatLib.CategoryTheory.Monoidal.SuperLines
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.TensorCategory.Condensation.Cocompleteness
public import CatLib.FusionCategory.Symmetric.ScalarSplitting

/-! # Targets for iterated scalar extension

The category of modules over a nonzero commutative algebra again has
the structure needed for the next application of the splitting lemma.
Keeping the left-adjoint property ensures that each stage preserves
colimits.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w

-- The module category over such an object lives in Type (max u v) again.
set_option linter.checkUnivs false in
/-- A target admitting the constructions used to split off a unit. -/
structure SplittingTarget (k : Type w) [Field k] where
  obj : Type (max u v)
  [cat : Category.{v} obj]
  [tensor : MonoidalCategory obj]
  [symm : SymmetricCategory obj]
  [ab : Abelian obj]
  [monAdd : MonoidalPreadditive obj]
  [linear : Linear k obj]
  [monLin : MonoidalLinear k obj]
  [closed : MonoidalClosed obj]
  [cocomplete : HasColimits obj]
  [separates : HasSeparator obj]
  [compact : IsFinitelyPresentable.{0} (𝟙_ obj)]
  nonzero : ¬ IsZero (𝟙_ obj)

namespace SplittingTarget
attribute [instance] cat tensor symm ab monAdd linear monLin closed cocomplete separates compact
variable {k : Type w} [Field k]

/-- The functors along which a decomposition is transported. -/
structure Extension (C E : SplittingTarget.{v,u} k) where
  F : C.obj ⥤ E.obj
  [braided : F.Braided]
  [additive : F.Additive]
  [linear : F.Linear k]
  [left : F.IsLeftAdjoint]

attribute [instance] Extension.braided Extension.additive Extension.linear Extension.left

def identity (C : SplittingTarget.{v,u} k) : Extension C C where
  F := 𝟭 _

def Extension.comp {C D E : SplittingTarget.{v,u} k}
    (e : Extension C D) (f : Extension D E) : Extension C E where
  F := e.F ⋙ f.F

variable (C : SplittingTarget.{v,u} k) (A : C.obj) [MonObj A] [IsCommMonObj A]
    (nz : ¬ IsZero A)

local instance epiTensorator (M N : LocalModules A) :
    Epi (Functor.LaxMonoidal.μ (LocalModules.forget A) M N) := by
  rw [LocalModules.forget_tensorator]
  infer_instance

/-- The next category in the tower of commutative scalar extensions. -/
def modules (nz : ¬ IsZero A) : SplittingTarget.{v,u} k := by
  let := LocalModules.abelian A
  let := monoidalPreadditiveOfEpiTensorators (LocalModules.forget A)
  let := monoidalLinearOfEpiTensorators (LocalModules.forget A) k
  exact {
    obj := LocalModules A
    closed := LocalModules.closed A
    cocomplete := LocalModules.hasColimits A
    separates := LocalModules.hasSeparator A
    compact := LocalModules.finitelyPresentable_of_free A (𝟙_ C.obj) _
      (RightModules.freeUnitIsoRegular A)
    nonzero := fun h => nz ((LocalModules.forget A).map_isZero h)
  }

/-- Actual extension of scalars, by the free module functor. -/
def extendScalars (nz : ¬ IsZero A) : Extension C (C.modules A nz) where
  F := LocalModules.symmetricFree A
  braided := LocalModules.symmetricFreeBraided A
  additive := by
    constructor
    intro X Y f g
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    change (f + g) ▷ A = f ▷ A + g ▷ A
    simp
  linear := by
    constructor
    intro X Y f c
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    change (c • f) ▷ A = c • f ▷ A
    simp
  left := by
    apply (Functor.isLeftAdjoint_comp_iff_left _ (IsLocalModule A).ι).mp
    exact (rightModuleMonad A).adj.isLeftAdjoint

end SplittingTarget
end CatLib
