/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:59:52 +08:00
-/
module

public import CatLib.FusionCategory.Center.CanonicalOrbit
public import CatLib.FusionCategory.Center.CanonicalSupport
public import CatLib.FusionCategory.Center.UnitCardinality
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
attribute [local instance] centerRigid FusionCategory.center ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [FusionCategory k C]
local notation "Z" => Center C
local notation "Q" => fusionForm k Z
local notation "P" => ClosedSimpleClasses.Category (invertibles k Z)
local notation "K" => MonoidHom.ker (forgetUnits C)
local notation "b" => unitRestriction k C
local notation "s" => hasScalarEnd_unit k (C := Z)

/-- The kernel of forgetting the half-braiding is the support of the
canonical class. -/
theorem support_canonicalCondensable :
    letI := finiteUnits k Z
    (support (canonicalCondensable k C)).val = K := by
  let := finiteUnits k Z
  rw [canonicalCondensable,support_of]
  exact canonicalAlgebra_support k C

/-- Among pointed connected étale algebras inside the canonical algebra
the largest one corresponds to the entire kernel. -/
theorem pointed_subalgebra_iff (H : letI := finiteUnits k Z; (Q).IsotropicSubgroups) :
    ofIsotropic k Z H ≤ canonicalCondensable k C ↔ H.val ≤ K := by
  let := finiteUnits k Z
  rw [ofIsotropic_gc]
  change H.val ≤ (support (canonicalCondensable k C)).val ↔ _
  rw [support_canonicalCondensable]

/-- The right kernel of the evaluation pairing, with its self-braiding
form, is realized by the local modules of an actual connected étale
algebra in the pointed part of the center. The rank-one criterion does
not require that the pointed subcategory be nondegenerate. -/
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
  let := innerKernelCommGroup k C
  let := finite_innerKernel k C
  let := PointedFusionCategory.ofExisting k P (invertibles_pointed k Z)
  let H : (Q).IsotropicSubgroups := ⟨K,isotropic_ker_forgetUnits s⟩
  have eq : support (canonicalCondensable k C) = H :=
    Subtype.ext (support_canonicalCondensable k C)
  obtain ⟨A,m,a,h,t⟩ := exists_pointed_reduction H
  let := a.1.1
  let := a.localPointedFusion
  let := a.localPointedFusion.rigid
  let := finiteUnits k (LocalModules A)
  let : Simple (𝟙_ (LocalModules A)) := FusionCategory.simpleUnit k
  obtain ⟨f,hf⟩ := (PreMetricForm.isometry_iff _ _).mp t
  let e := (reductionEquiv s).symm.trans f
  have card : Nat.card (SimpleClass (LocalModules A)) = Nat.card (b).flip.ker :=
    Nat.card_congr ((simpleClassEquivTensorUnits a.pointed_localModules).trans e.symm.toEquiv)
  refine ⟨A,m,a,by rw [eq,h],⟨e,fun x => hf ((reductionEquiv s).symm x)⟩,card,?_⟩
  rw [card,Subgroup.card_eq_one,MonoidHom.ker_eq_bot_iff]

end CatLib.FusionCenter
