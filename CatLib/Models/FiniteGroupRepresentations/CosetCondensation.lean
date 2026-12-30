/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:01:34 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Etale
public import CatLib.Models.FiniteGroupRepresentations.BraidedRestriction
public import CatLib.FusionCategory.TransparentComparison
public import CatLib.FusionCategory.CondensationTransport

/-! # Condensation of functions on a coset space

Extension along evaluation at the identity coset identifies local modules
over the algebra of functions on `G/H` with representations of `H`.
On free modules this comparison recovers restriction of representations.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory CondensableAlgebraClass
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u
variable (k : Type u) [Field k] {G : Type u} [Group G] (H : Subgroup G)

theorem restrict_additive : (restrict k H).Additive := ⟨by intros; rfl⟩
theorem restrict_linear : (restrict k H).Linear k := ⟨by intros; rfl⟩

attribute [local instance] precomposeBraided restrict_additive restrict_linear
variable [Finite G]

local notation "Alg" => cosetAlgebra k G H
local notation "R" => restrict k H

/-- Evaluation at the identity coset is an algebra character after restriction. -/
def cosetCharacter : (R).mapMon.obj Alg ⟶ Mon.trivial (FDRep k H) := by
  let e : ((R).mapMon.obj Alg).X ⟶ 𝟙_ (FDRep k H) :=
    { hom := InducedCategory.homMk (ModuleCat.ofHom (LinearMap.proj ((1 : G) : G ⧸ H)))
      comm := fun h => by
        apply InducedCategory.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        have fixed : (h : G)⁻¹ • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) :=
          MulAction.mem_stabilizer_iff.mp (by rw [MulAction.stabilizer_quotient]; exact H.inv_mem h.2)
        exact congrArg (f : G ⧸ H → k) fixed }
  refine Mon.Hom.mk' e ?_ ?_
  · apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl
  · apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro f g
    rfl

theorem coset_transparent (V : FDRep k G) : Centralizes V (Alg).X :=
  centralizes_of_symmetric V _

variable [IsAlgClosed k] [NeZero (Nat.card G : k)]

omit [IsAlgClosed k] [Finite G] in
theorem subgroup_nonzero : NeZero (Nat.card H : k) := by
  constructor
  intro h
  apply NeZero.ne (Nat.card G : k)
  rw [← H.card_mul_index, Nat.cast_mul, h, zero_mul]

attribute [local instance] subgroup_nonzero

theorem coset_dimension :
    fusionGlobalFPDim (C := FDRep k G) k / fusionFPDim k (Alg).X =
      fusionGlobalFPDim (C := FDRep k H) k := by
  have nz := (fusionFPDim_pos_of_nonzero k (Alg).X (cosetAlgebra_etale k G H).not_isZero).ne'
  rw [div_eq_iff nz,globalFPDim,globalFPDim]
  change (Nat.card G : ℝ) = Nat.card H * fpDim (cosetClass k H)
  rw [fpDim_cosetClass, ← Nat.cast_mul, H.card_mul_index]

/-- Restriction descends to the category of all modules over the coset algebra. -/
def cosetModuleEquivalence :
    letI := RightModules.braidedOfTransparent (Alg).X (coset_transparent k H)
    LinearBraidedEquivalence k (RightModules (Alg).X) (FDRep k H) :=
  RightModules.augmentedEquivalence (k := k) (A := (Alg).X) (R) (coset_transparent k H)
    (cosetAlgebra_etale k G H) (restrict_dominant k H) (cosetCharacter k H)
    (coset_dimension k H)

/-- Condensation of the function algebra of `G/H` yields `Rep(H)`. -/
def cosetCondensation : LinearBraidedEquivalence k (LocalModules (Alg).X) (FDRep k H) :=
  LocalModules.augmentedEquivalence (k := k) (A := (Alg).X) (R) (coset_transparent k H)
    (cosetAlgebra_etale k G H) (restrict_dominant k H) (cosetCharacter k H)
    (coset_dimension k H)

/-- Free induction followed by descent is naturally isomorphic to subgroup
restriction. -/
def freeCosetCondensation :
    letI := RightModules.braidedOfTransparent (Alg).X (coset_transparent k H)
    (rightModuleMonad (Alg).X).free ⋙ (cosetModuleEquivalence k H).equiv.functor ≅ R :=
  RightModules.augmentedFreeIso (R) (Alg) (cosetCharacter k H)

theorem freeCosetCondensation_monoidal :
    letI := RightModules.braidedOfTransparent (Alg).X (coset_transparent k H)
    (freeCosetCondensation k H).hom.IsMonoidal :=
  RightModules.augmentedEquivalence_free_monoidal (R) (coset_transparent k H)
    (cosetAlgebra_etale k G H) (restrict_dominant k H) (cosetCharacter k H)
    (coset_dimension k H)

/-- The canonical local free functor for the algebra of the coset space. -/
abbrev freeCoset := LocalModules.freeOn (𝟭 (FDRep k G)) (Alg).X (coset_transparent k H)

/-- The local free functor followed by descent recovers restriction as a
tensor functor. -/
def freeCosetLocal :
    freeCoset k H ⋙ (cosetCondensation k H).equiv.functor ≅ R :=
  LocalModules.augmentedEquivalenceFreeIso (R) (coset_transparent k H)
    (cosetAlgebra_etale k G H) (restrict_dominant k H) (cosetCharacter k H)
    (coset_dimension k H)

instance freeCosetLocal_monoidal :
    (freeCosetLocal k H).hom.IsMonoidal :=
  LocalModules.augmentedEquivalence_free_monoidal (R) (coset_transparent k H)
    (cosetAlgebra_etale k G H) (restrict_dominant k H) (cosetCharacter k H)
    (coset_dimension k H)

end CatLib.FiniteGroupRepresentations
