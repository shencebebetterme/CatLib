module

public import CatLib.FusionCategory.Center.Colimits

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-! # Abelianness from the underlying coimage-image comparison -/

@[expose] public section
noncomputable section
namespace CategoryTheory.Center

open Limits
open MonoidalCategory

/-- A conservative additive functor preserving finite limits and colimits into an
abelian category detects that all coimage-image comparisons are isomorphisms. -/
@[instance_reducible] def abelianOfConservativeFunctor
    {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [HasFiniteLimits A] [HasFiniteColimits A] [Abelian B] (F : A ⥤ B) [F.Additive]
    [F.ReflectsIsomorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Abelian A := by
  letI comparison {X Y : A} (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) := by
    let : IsIso (F.map (Abelian.coimageImageComparison f)) :=
      (Arrow.isIso_iff_isIso_of_isIso (Abelian.PreservesCoimageImageComparison.iso F f).hom).mpr
        inferInstance
    exact isIso_of_reflects_iso _ F
  exact Abelian.ofCoimageImageComparisonIsIso

/-- The Drinfeld center of a rigid abelian monoidal category is abelian, using the
pointwise addition on its hom groups. -/
instance {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [Abelian C]
    [MonoidalPreadditive C] : Abelian (Center C) :=
  abelianOfConservativeFunctor (forget C)

/-- Simplicity of the unit passes from a rigid abelian base to its Drinfeld center. -/
instance {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [Abelian C]
    [MonoidalPreadditive C] [Simple (𝟙_ C)] : Simple (𝟙_ (Center C)) := by
  let : Simple ((forget C).obj (𝟙_ (Center C))) := inferInstanceAs (Simple (𝟙_ C))
  exact (forget C).simple_of_simple_obj _

/-- If every endomorphism of the underlying object is a unique scalar, the same
holds for its central endomorphisms. This applies in particular to the tensor unit. -/
theorem scalarEnd {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] (k : Type*) [CommSemiring k] [Linear k C] [MonoidalLinear k C]
    (X : Center C) (h : Function.Bijective (algebraMap k (End X.1))) :
    Function.Bijective (algebraMap k (End X)) := by
  have scalar (r : k) : ((algebraMap k (End X) r).asHom).f =
      (algebraMap k (End X.1) r).asHom := rfl
  constructor
  · intro r s hrs
    apply h.injective
    exact End.ext (by simpa only [scalar] using congrArg (fun z : End X => z.asHom.f) hrs)
  · intro f
    obtain ⟨r, hr⟩ := h.surjective (End.of f.asHom.f)
    exact ⟨r, End.ext (Center.ext _ _ ((scalar r).trans (congrArg End.asHom hr)))⟩

end CategoryTheory.Center
