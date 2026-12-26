/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Modular.Spherical
public import CatLib.TensorCategory.PositiveDimensions
public import CatLib.TensorCategory.SuperVector
public import CatLib.FusionCategory.Unitarity.Spherical
public import CatLib.TensorCategory.Braided.Equivalence

@[expose] public section
open CatLib
/-! # Minimal modular extensions -/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory

universe v u

variable (B : Type u) [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- A super-modular category: a pre-modular category which is unitary, carries the spherical
structure with positive dimensions, and has super vector spaces as its Müger centre.

-/
def IsSuperModular [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B]
    [RibbonStructure B] : Prop :=
  IsFusionCategory ℂ B ∧ IsUnitary B ∧ HasPositiveDimensions B ∧ HasSuperVectorMuegerCentre B

/-- A minimal modular extension of a braided category `B`: a modular category, with or without a
unitary structure, and a braided, fully faithful, linear functor from `B` to it, such that the
objects centralizing the image of the Müger centre of `B` are exactly those in the image of `B`.

-/
structure MinimalModularExtension where
  /-- The objects of the modular category. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear ℂ carrier]
  [monoidal : MonoidalCategory carrier]
  [monoidalPreadditive : MonoidalPreadditive carrier]
  [monoidalLinear : MonoidalLinear ℂ carrier]
  [rigid : RigidCategory carrier]
  [braided : BraidedCategory carrier]
  [ribbon : RibbonStructure carrier]
  [isModular : IsModularCategory ℂ carrier]
  /-- The embedding of `B`. -/
  incl : B ⥤ carrier
  [inclBraided : incl.Braided]
  [inclAdditive : incl.Additive]
  [inclLinear : incl.Linear ℂ]
  [inclFull : incl.Full]
  [inclFaithful : incl.Faithful]
  /-- The extension is minimal: the centralizer of the image of the Müger centre is the image. -/
  centralizer_eq : braidedCentralizer ((mugerCenter B).map incl) = incl.essImage

namespace MinimalModularExtension

variable {B}

noncomputable instance (M : MinimalModularExtension B) : Category.{v} M.carrier :=
  M.category

noncomputable instance (M : MinimalModularExtension B) : Abelian M.carrier :=
  M.abelian

noncomputable instance (M : MinimalModularExtension B) : Linear ℂ M.carrier :=
  M.linear

noncomputable instance (M : MinimalModularExtension B) : MonoidalCategory M.carrier :=
  M.monoidal

noncomputable instance (M : MinimalModularExtension B) : RigidCategory M.carrier :=
  M.rigid

noncomputable instance (M : MinimalModularExtension B) : BraidedCategory M.carrier :=
  M.braided

/-- The extension is unitary: its category is unitary and its simple objects have positive
dimensions.

-/
def IsUnitaryExtension (M : MinimalModularExtension B) : Prop :=
  letI := M.ribbon
  IsUnitary M.carrier ∧ HasPositiveDimensions M.carrier

end MinimalModularExtension

end CatLib.FusionCategory
