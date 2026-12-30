/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:59:52 +08:00
-/
module

public import CatLib.FusionCategory.Center.CanonicalOrbit
public import CatLib.FusionCategory.Center.CanonicalSupport
public import CatLib.FusionCategory.Center.UnitCardinality
public import CatLib.FusionCategory.Grading.CentralCharacters
public import CatLib.FusionCategory.Pointed.EtaleAction
public import CatLib.FusionCategory.Pointed.EtaleCore
public import CatLib.FusionCategory.Pointed.ReducedRealization

/-! # Condensing the invertible part of the canonical algebra

We identify the largest pointed subalgebra of the canonical Lagrangian
algebra. Inside the pointed subcategory of the center its local modules
realize the quadratic form on the inner classes acting trivially under
every tensor automorphism of the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory PointedBraiding ClosedSimpleClasses
  CondensableAlgebraClass
attribute [local instance] centerRigid ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable (k : Type*) [Field k] [IsAlgClosed k]
    (C : Type*) [Category* C] [FusionCategory k C]
local notation "Z" => Center C
local notation "Q" => fusionForm k Z
local notation "P" => ClosedSimpleClasses.Category (invertibles k Z)
local notation "K" => MonoidHom.ker (forgetUnits C)
local notation "b" => unitRestriction k C
local notation "s" => hasScalarEnd_unit k (C := Z)

section
variable [IsFusionCategory k (Center C)]
attribute [local instance] fusionOfCenter centerCondensableAction

/-- The kernel of forgetting the half-braiding is the support of the
canonical class. -/
theorem support_canonicalCondensable :
    letI := finiteUnits k Z
    (support (canonicalCondensable k C)).val = K := by
  let := finiteUnits k Z
  rw [canonicalCondensable,support_of]
  exact canonicalAlgebra_support k C

/-- No part of the kernel is lost on passing to the largest pointed
étale subalgebra, including in positive characteristic. -/
theorem pointedCore_canonical_support [Fintype (SimpleClass Z)] :
    (pointedSupport k Z (pointedCore (canonicalCondensable k C))).val = K := by
  let := finiteUnits k Z
  rw [pointedCore_support, support_canonicalCondensable]
  exact (primeToCharSubgroup_inf_eq K).mpr (card_forgetUnits_ker_ne_zero k C)

theorem pointedPart_canonical_support :
    (support (pointedPart (canonicalCondensable k C))).val = K := by
  let := SimpleClass.fintype k Z
  exact pointedCore_canonical_support k C

theorem fpDim_pointedPart_canonical :
    fpDim (pointedPart (canonicalCondensable k C)) = Nat.card K := by
  rw [(pointedPart_eq_self_iff _).mp (pointedPart_idem _), pointedPart_canonical_support]

theorem pointedPart_canonical_eq_bot_iff :
    pointedPart (canonicalCondensable k C) = ⊥ ↔ Function.Injective (forgetUnits C) := by
  rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.card_eq_one]
  constructor
  · intro eq
    have h := fpDim_pointedPart_canonical k C
    rw [eq,fpDim_bot,eq_comm,Nat.cast_eq_one] at h
    exact h
  intro card
  by_contra ne
  have gt := CondensableAlgebraClass.strictMono_fpDim (bot_lt_iff_ne_bot.mpr ne)
  rw [fpDim_pointedPart_canonical, card, Nat.cast_one, fpDim_bot] at gt
  exact lt_irrefl _ gt

/-- Braided autoequivalences stabilize the pointed subalgebra precisely
when their permutations of invertible classes preserve the forgetful kernel. -/
theorem stabilizes_pointedPart_canonical_iff (g : BraidedAutEquivClass k Z) :
    g ∈ MulAction.stabilizer (BraidedAutEquivClass k Z)
      (pointedPart (canonicalCondensable k C)) ↔
      (K).map (BraidedAutEquivClass.invertibleAction k Z g).toMonoidHom = K := by
  refine (BraidedAutEquivClass.mem_stabilizer_pointedPart_iff
    g (canonicalCondensable k C)).trans ?_
  rw [pointedPart_canonical_support]

/-- In particular the induction subgroup preserves the forgetful kernel. -/
theorem induction_preserves_forgetUnits_ker (g : BraidedAutEquivClass k Z)
    (hg : g ∈ (inductionHom k C).range) :
    (K).map (BraidedAutEquivClass.invertibleAction k Z g).toMonoidHom = K := by
  rw [canonicalCondensable_stabilizer] at hg
  exact (stabilizes_pointedPart_canonical_iff k C g).mp
    (BraidedAutEquivClass.stabilizer_le_pointedPart _ hg)

/-- A braided equivalence of centers identifies the pointed parts of
the canonical algebras precisely if it identifies the forgetful kernels. -/
theorem map_pointedPart_canonical_iff {B : Type*} [Category* B] [FusionCategory k B]
    [IsFusionCategory k (Center B)] (E : LinearBraidedEquivalence k (Center B) Z) :
    E.condensableClasses (pointedPart (canonicalCondensable k B)) =
      pointedPart (canonicalCondensable k C) ↔
      (forgetUnits B).ker.map (Units.map (Skeleton.monoidHom E.equiv.functor)) = K := by
  rw [LinearBraidedEquivalence.map_pointedPart_iff, pointedPart_canonical_support,
    pointedPart_canonical_support]

/-- An actual pointed algebra embeds in the canonical algebra if and
only if forgetting sends each of its invertible summands to the unit. -/
theorem embeds_canonical_iff {A : Z} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A)
    (p : pointedSubcategory A) :
    of a ≤ canonicalCondensable k C ↔ a.invertibleSupport ≤ K := by
  rw [← support_canonicalCondensable k C]
  exact a.le_iff_of_pointed (canonicalAlgebra_lagrangian_of_isFusion k C).1 p

/-- The right kernel of the evaluation pairing, with its self-braiding
form, is realized by the local modules of an actual connected étale
algebra in the pointed part of the center. The rank-one criterion does
not require that the pointed subcategory be nondegenerate. -/
theorem pointed_condensation_of_fusion_center [Fintype (SimpleClass Z)] :
    letI := finiteUnits k Z
    letI := innerKernelCommGroup k C
    letI := finite_innerKernel k C
    letI := PointedFusionCategory.ofExisting k P (invertibles_pointed k Z)
    ∃ A : P, ∃ _ : MonObj A, ∃ a : IsConnectedEtaleAlgebraObject k A,
      of a = pointedCore (canonicalCondensable k C) ∧
      (letI := a.1.1
       letI := a.localPointedFusion
       letI := finiteUnits k (LocalModules A)
       (∃ e : (b).flip.ker ≃* (Skeleton (LocalModules A))ˣ,
        ∀ x, (fusionForm k (LocalModules A)).q (e x) = (fixedInnerForm s).q x) ∧
       Nat.card (SimpleClass (LocalModules A)) = Nat.card (b).flip.ker ∧
       (Nat.card (SimpleClass (LocalModules A)) = 1 ↔ Function.Injective (b).flip)) := by
  let := finiteUnits k Z
  let := innerKernelCommGroup k C
  let := finite_innerKernel k C
  let := PointedFusionCategory.ofExisting k P (invertibles_pointed k Z)
  let H : (Q).IsotropicSubgroups := ⟨K,isotropic_ker_forgetUnits s⟩
  obtain ⟨A,m,a,h,t⟩ := (exists_pointed_reduction_iff H).mpr (card_forgetUnits_ker_ne_zero k C)
  have eq : of a = pointedCore (canonicalCondensable k C) := by
    apply (pointedSupport k Z).injective
    exact ((pointedSupport_eq_iff (of a) H).mpr h).trans
      (Subtype.ext (pointedCore_canonical_support k C).symm)
  let := a.1.1
  let := a.localPointedFusion
  let := a.localPointedFusion.rigid
  let := finiteUnits k (LocalModules A)
  let : Simple (𝟙_ (LocalModules A)) := FusionCategory.simpleUnit k
  obtain ⟨f,hf⟩ := (PreMetricForm.isometry_iff _ _).mp t
  let e := (reductionEquiv s).symm.trans f
  have card : Nat.card (SimpleClass (LocalModules A)) = Nat.card (b).flip.ker :=
    Nat.card_congr ((simpleClassEquivTensorUnits a.pointed_localModules).trans e.symm.toEquiv)
  refine ⟨A,m,a,eq,⟨e,fun x => hf ((reductionEquiv s).symm x)⟩,card,?_⟩
  rw [card,Subgroup.card_eq_one,MonoidHom.ker_eq_bot_iff]

end

section
variable [CharZero k]
attribute [local instance] FusionCategory.center

/-- Among pointed connected étale algebras inside the canonical algebra
the largest one corresponds to the entire kernel. -/
theorem pointed_subalgebra_iff (H : letI := finiteUnits k Z; (Q).IsotropicSubgroups) :
    ofIsotropic k Z H ≤ canonicalCondensable k C ↔ H.val ≤ K := by
  let := finiteUnits k Z
  rw [ofIsotropic_gc]
  change H.val ≤ (support (canonicalCondensable k C)).val ↔ _
  rw [support_canonicalCondensable]

/-- In characteristic zero the full isotropic subgroup correspondence
expresses the same realization as a specified algebra class. -/
theorem pointed_condensation [Fintype (SimpleClass Z)] :
    letI := finiteUnits k Z
    letI := innerKernelCommGroup k C
    letI := finite_innerKernel k C
    letI := PointedFusionCategory.ofExisting k P (invertibles_pointed k Z)
    ∃ A : P, ∃ _ : MonObj A, ∃ a : IsConnectedEtaleAlgebraObject k A,
      of a = pointedIsotropicEquiv k Z (support (canonicalCondensable k C)) ∧
      (letI := a.1.1
       letI := a.localPointedFusion
       letI := finiteUnits k (LocalModules A)
       (∃ e : (b).flip.ker ≃* (Skeleton (LocalModules A))ˣ,
        ∀ x, (fusionForm k (LocalModules A)).q (e x) = (fixedInnerForm s).q x) ∧
       Nat.card (SimpleClass (LocalModules A)) = Nat.card (b).flip.ker ∧
       (Nat.card (SimpleClass (LocalModules A)) = 1 ↔ Function.Injective (b).flip)) := by
  let := finiteUnits k Z
  rw [← pointedCore_eq_pointedIsotropicEquiv]
  exact pointed_condensation_of_fusion_center k C

end

end CatLib.FusionCenter
