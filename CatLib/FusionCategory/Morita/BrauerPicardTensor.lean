/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:02:10 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardTransport
public import CatLib.FusionCategory.BraidedAutIndex
public import CatLib.CategoryTheory.Monoidal.TensorRepresentatives

/-!
# The Brauer–Picard categorical group

Transport towards the right composes in the same order as the balanced
products. Use the universal pairings for the tensor constraints, and
the ordinary half-braiding on the regular bimodule for the unit.

See quantum-topology R1248 (4934c65), copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard
open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid
open FiniteSemisimpleBimoduleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]

attribute [local instance] FusionCategory.center
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

instance transportsMonoidal : MonoidalCategory (Transports k C) := by
  let := (FusionCategory.center k C).rigid
  let A : BraidedFusionCat.{u,u,u+1} k :=
    { carrier := Center C, isFusion := AdmitsFusion.ofExisting k _ }
  exact inferInstanceAs (MonoidalCategory (EndMonoidal A))

variable {k C} {M N P : BrauerPicard k C}

/-- A product with arbitrary target determines a multiplication arrow
in the center groupoid. -/
def multiplication (T : BimoduleTensorProduct.{u,u+1} k C C C
    M.val.carrier N.val.carrier P.val.carrier) : onCenter M ⊗ onCenter N ≅ onCenter P :=
  let a := T.transportMap M.property.translation N.property.translation P.property.translation P.property
  BraidedEquivalenceGroupoid.isoMk a.val a.property

def comparison {X Y : Transports k C} (f : X ⟶ Y) : X.of.obj.toFunctor ≅ Y.of.obj.toFunctor :=
  asIso (natTrans f)

theorem realizes_multiplication (T : BimoduleTensorProduct.{u,u+1} k C C C
    M.val.carrier N.val.carrier P.val.carrier) :
    T.Realizes M.property.translation N.property.translation P.property.translation
      (comparison (multiplication T).hom) :=
  T.transportMap_spec M.property.translation N.property.translation P.property.translation P.property

variable (k C)
local notation "𝒯" => transportFunctor k C
local notation "I" => regular k C

/-- Identify the action of the regular bimodule with the identity. -/
def regularComparison : transport (I) ≅ 𝟭 (Center C) :=
  (I).property.translation.changeIso (M := (I).val) (N := (I).val)
    (CentralTranslationComparison.regularIdentity C)
    (BimoduleCategoryEquivalence.refl C C (I).val.carrier)

instance regularComparison_monoidal : (regularComparison k C).hom.IsMonoidal :=
  inferInstanceAs (CentralTranslationComparison.changeIso (M := (I).val) (N := (I).val)
    (I).property.translation (CentralTranslationComparison.regularIdentity C)
    (BimoduleCategoryEquivalence.refl C C (I).val.carrier)).hom.IsMonoidal

def tensorRepresentatives : TensorRepresentatives (𝒯) where
  unit := I
  tensor := product
  tensorIso M N := multiplication (relativeProduct M N)
  unitIso := (BraidedEquivalenceGroupoid.isoMk (F := onCenter (I)) (G := 𝟙_ (Transports k C))
    (regularComparison k C) (regularComparison_monoidal k C)).symm

instance monoidal : MonoidalCategory (BrauerPicard k C) := (tensorRepresentatives k C).monoidal

instance transportFunctor_monoidal : (𝒯).Monoidal := (tensorRepresentatives k C).functorMonoidal

theorem isCategoricalGroup : IsCategoricalGroup (BrauerPicard k C) := by
  refine ⟨inferInstance, fun M => (isTensorInvertible_map_iff (𝒯) M).mp ?_⟩
  apply (isTensorInvertible_mop_iff _).mp
  exact BraidedAut.isTensorInvertible (BraidedAut.ofLinear M.property.centerEquivalence)

variable {k C}

/-- Every automorphism group is identified with the invertible central
objects via monodromy. -/
def autEquiv (M : BrauerPicard k C) : Aut M ≃* (Skeleton (Center C))ˣ :=
  let e := MonoidalOpposite.unmopEquiv (Transports k C)
  let J := (𝒯) ⋙ e.inverse
  (Functor.FullyFaithful.ofFullyFaithful J).autMulEquivOfFullyFaithful M |>.trans
    (BraidedAut.index (FusionCenter.isMugerNondegenerate_center k)
      (BraidedAut.ofLinear M.property.centerEquivalence))

variable (k C)

def unitAut : Aut (𝟙_ (BrauerPicard k C)) ≃* (Skeleton (Center C))ˣ :=
  autEquiv _

end CatLib.BrauerPicard
