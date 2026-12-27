/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Local modules over a separable commutative algebra as the centralizer of the central functor.
-/
public import CatLib.TensorCategory.FreeModule.Retract
public import CatLib.TensorCategory.LocalBridge.EssSurj
public import CatLib.TensorCategory.LocalBridge.HalfBraiding
public import CatLib.TensorCategory.RevBraided

@[expose] public section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CatLib.FusionCenter.centerRigid
/-!
# Local modules as the centralizer of the central functor

Let `A` be a commutative separable algebra of a braided monoidal category `C`, and let `K'` be
the centralizer, in the Drinfeld centre of the category `CatLib.TensorCategory.ProjMod A` of retracts of
free `A`-modules, of the image of the central functor `CatLib.TensorCategory.ProjMod.central A`.

A local module `N` is a retract of the free module on `N` (`CatLib.LocalModules.toProjMod`), and
it has a half-braiding there (`CatLib.LocalModules.projectiveHalfBraiding`).  A morphism of `ProjMod A`
between the underlying objects of two objects of `K'` is a morphism of the centre, since every
retract of a free module is a retract of the underlying object of a value of the central
functor.  So local modules map to the centre, `CatLib.LocalModules.centerLift`, with values in
`K'`: this is the functor `CatLib.LocalModules.toCentralizer`, stated with target the category
`K'` taken with the reverse braiding.  It is full and faithful, additive and linear, and, when
idempotents split in `C`, essentially surjective, hence an equivalence.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace CatLib.LocalModules
open CatLib.TensorCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

/-- The image of a morphism of local modules among the retracts of free modules commutes with
the half-braidings of the two local modules. -/
theorem map_whiskerRight_comp_halfBraiding (hA : IsSeparableAlgebraObject A) {M N : LocalModules A}
    (f : M ⟶ N) (U : ProjMod A) :
    (toProjMod hA).map f ▷ U ≫ ((projectiveHalfBraiding hA N).β U).hom =
      ((projectiveHalfBraiding hA M).β U).hom ≫ U ◁ (toProjMod hA).map f :=
  Center.whiskerRight_comp_halfBraiding_of_centralizer_essImage (ProjMod.central A)
    ProjMod.exists_retract_forget_central (centralizer_mk hA M) (centralizer_mk hA N)
    ((toProjMod hA).map f) U

/-- The functor from the local modules over a commutative separable algebra `A` to the Drinfeld
centre of the retracts of free `A`-modules: a local module `N` goes to the retract of the free
module on `N` cut out by its action, with the half-braiding given by the inverse braidings of
the ambient category. -/
noncomputable def centerLift (hA : IsSeparableAlgebraObject A) :
    LocalModules A ⥤ Center (ProjMod A) :=
  Center.liftFunctor (toProjMod hA) (projectiveHalfBraiding hA) (map_whiskerRight_comp_halfBraiding hA)

/-- The image of a local module in the centre of the retracts of free modules centralizes the
image of the central functor. -/
theorem centralizer_centerLift (hA : IsSeparableAlgebraObject A) (N : LocalModules A) :
    braidedCentralizer (ProjMod.central A).essImage ((centerLift hA).obj N) :=
  centralizer_mk hA N

/-- The functor from the local modules over a commutative separable algebra `A` to the
centralizer of the image of the central functor in the Drinfeld centre of the retracts of free
`A`-modules, the centralizer being taken with the reverse braiding. -/
noncomputable def toCentralizer (hA : IsSeparableAlgebraObject A) :
    LocalModules A ⥤ RevBraided (braidedCentralizer (ProjMod.central A).essImage).FullSubcategory :=
  (braidedCentralizer (ProjMod.central A).essImage).lift (centerLift hA) (centralizer_centerLift hA)

instance toCentralizer_faithful (hA : IsSeparableAlgebraObject A) : (toCentralizer hA).Faithful where
  map_injective {M N} _ _ h := (toProjMod hA).map_injective
    (congrArg (fun φ : (toCentralizer hA).obj M ⟶ (toCentralizer hA).obj N =>
      (Center.forget (ProjMod A)).map φ.hom) h)

instance toCentralizer_full (hA : IsSeparableAlgebraObject A) : (toCentralizer hA).Full where
  map_surjective {M N} φ := by
    obtain ⟨f, hf⟩ := (toProjMod hA).map_surjective
      ((Center.forget (ProjMod A)).map φ.hom)
    exact ⟨f, ObjectProperty.hom_ext _ ((Center.forget _).map_injective hf)⟩

instance toCentralizer_essSurj [IsIdempotentComplete C] (hA : IsSeparableAlgebraObject A) :
    (toCentralizer hA).EssSurj where
  mem_essImage Z := by
    obtain ⟨N, ⟨i⟩⟩ := exists_toProjMod_iso_of_centralizer hA Z.property
    obtain ⟨φ, -⟩ := Center.exists_iso_of_centralizer_essImage (ProjMod.central A)
      ProjMod.exists_retract_forget_central (centralizer_centerLift hA N) Z.property i
    exact ⟨N, ⟨(braidedCentralizer (ProjMod.central A).essImage).isoMk φ⟩⟩

/-- When idempotents split in `C`, the local modules over a commutative separable algebra `A`
are the centralizer of the image of the central functor in the Drinfeld centre of the retracts
of free `A`-modules. -/
instance toCentralizer_isEquivalence [IsIdempotentComplete C] (hA : IsSeparableAlgebraObject A) :
    (toCentralizer hA).IsEquivalence where

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

instance centerLift_additive (hA : IsSeparableAlgebraObject A) : (centerLift hA).Additive where
  map_add {X Y f g} := (Center.forget _).map_injective (by
    change (toProjMod hA).map (f + g) = (toProjMod hA).map f + (toProjMod hA).map g
    exact Functor.map_add _)

instance toCentralizer_additive (hA : IsSeparableAlgebraObject A) : (toCentralizer hA).Additive :=
  SubcategoryLift.additive (braidedCentralizer (ProjMod.central A).essImage) (centerLift hA)
    (centralizer_centerLift hA)

variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]

instance centerLift_linear (hA : IsSeparableAlgebraObject A) : (centerLift hA).Linear k where
  map_smul {X Y} f c := (Center.forget _).map_injective (by
    change (toProjMod hA).map (c • f) = c • (toProjMod hA).map f
    exact Functor.map_smul _ _ _)

instance toCentralizer_linear (hA : IsSeparableAlgebraObject A) : (toCentralizer hA).Linear k :=
  SubcategoryLift.linear (braidedCentralizer (ProjMod.central A).essImage) (centerLift hA)
    (centralizer_centerLift hA)

end Linear

end CatLib.LocalModules
