/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:49:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CategoricalGroupModel

/-! # The skeletal monoidal groupoid of a three-cocycle (EGNO 2.3.8, 2.6.1)

This is the categorical group model with trivial action on the coefficient
group. The functors of §2.6 fix this group as well as its action.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory

variable {G H A : Type*} [Group G] [Group H] [CommGroup A]

/-- Ordinary associator cocycles are twisted cocycles for the trivial action. -/
theorem IsAssociatorCocycle.trivialAction {ω : G → G → G → A} (hω : IsAssociatorCocycle ω) :
    IsTwistedThreeCocycle 1 ω := hω

/-- The trivial-action case of the skeletal categorical group. -/
abbrev SkeletalCocycle (ω : G → G → G → A) (hω : IsAssociatorCocycle ω) :=
  CategoricalGroupModel (1 : G →* MulAut A) ω hω.trivialAction

namespace SkeletalCocycle

open CategoricalGroupModel (Hom degree)
export CategoricalGroupModel (ext scalarIso scalarIso_hom scalar_id scalar_comp
  scalar_eqToHom degree_tensor degree_unit scalar_whiskerRight scalar_associator
  scalar_leftUnitor scalar_rightUnitor)

variable {ω : G → G → G → A} {hω : IsAssociatorCocycle ω}

local notation "D" => SkeletalCocycle ω hω

/-- The monoidal structure inherited from the trivial action. -/
abbrev monoidalCategory : MonoidalCategory D := inferInstance

theorem skeletal (hω : IsAssociatorCocycle ω) : Skeletal (SkeletalCocycle ω hω) :=
  CategoricalGroupModel.skeletal hω.trivialAction

variable {X Y Z : SkeletalCocycle ω hω}

@[simp] theorem scalar_whiskerLeft (X : D) (f : Y ⟶ Z) : (X ◁ f).scalar = f.scalar := rfl

@[simp] theorem scalar_tensor {W : D} (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ g).scalar = f.scalar * g.scalar := rfl

variable {η : H → H → H → A} (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η)
    (f : G →* H)

/-- The underlying functor acts on degrees by `f` and fixes `A` on arrows. -/
def functor : SkeletalCocycle ω hω ⥤ SkeletalCocycle η hη :=
  CategoricalGroupModel.functor hω.trivialAction hη.trivialAction f (MonoidHom.id A)

@[simp] theorem functor_obj_degree (X : SkeletalCocycle ω hω) :
    ((functor hω hη f).obj X).degree = f X.degree := rfl

@[simp] theorem functor_map_scalar {X Y : SkeletalCocycle ω hω} (p : X ⟶ Y) :
    ((functor hω hη f).map p).scalar = p.scalar := rfl

instance faithful : (functor hω hη f).Faithful where
  map_injective h := by
    have eq := congrArg CategoricalGroupModel.Hom.scalar h
    exact CategoricalGroupModel.Hom.ext eq

/-- A natural transformation, even without any monoidality condition,
forces equality of the maps on degrees. -/
theorem eq_of_natTrans {g : G →* H} (t : functor hω hη f ⟶ functor hω hη g) : f = g := by
  ext a
  exact congrArg degree (t.app ⟨a⟩).eq

/-- The coefficient-fixing functor is an equivalence precisely for a group
isomorphism on degrees. -/
theorem isEquivalence_iff : (functor hω hη f).IsEquivalence ↔ Function.Bijective f := by
  exact (CategoricalGroupModel.isEquivalence_iff hω.trivialAction hη.trivialAction f
    (MonoidHom.id A)).trans (and_iff_left Function.bijective_id)

variable {hω hη}

/-- The convention of §2.6 keeps the given copy of `A` fixed on arrows.
For a general monoidal functor this is an additional condition. -/
def FixesCoefficients (F : SkeletalCocycle ω hω ⥤ SkeletalCocycle η hη) : Prop :=
  ∀ {X Y} (p : X ⟶ Y), (F.map p).scalar = p.scalar

theorem functor_fixesCoefficients : FixesCoefficients (functor hω hη f) := fun _ => rfl

variable (F : SkeletalCocycle ω hω ⥤ SkeletalCocycle η hη) [F.Monoidal]

/-- The map on degrees is multiplicative by the unit and tensor comparisons. -/
def degreeHom : G →* H where
  toFun a := (F.obj ⟨a⟩).degree
  map_one' := (congrArg degree (Functor.LaxMonoidal.ε F).eq).symm
  map_mul' a b := (congrArg degree (Functor.LaxMonoidal.μ F ⟨a⟩ ⟨b⟩).eq).symm

/-- No other data on the underlying functor remain when the coefficients
are fixed, since the categories are skeletal. -/
theorem eq_functor (h : FixesCoefficients F) : F = functor hω hη (degreeHom F) := by
  refine CategoryTheory.Functor.ext (fun X => rfl) ?_
  intro X Y p
  apply Hom.ext
  change (F.map p).scalar = (1 : A) * (p.scalar * 1)
  rw [h p, one_mul, mul_one]

end SkeletalCocycle
end CatLib
