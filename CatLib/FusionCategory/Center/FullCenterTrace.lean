/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:49:39 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.CommutativeEnd
public import CatLib.FusionCategory.Center.FullCenterLagrangian
public import CatLib.FusionCategory.Center.DualDimension
public import CatLib.FusionCategory.DrinfeldDimension
public import CatLib.FusionCategory.Witt.CenterPositivity
public import CatLib.TensorCategory.Condensation.ReverseTensor

/-! # The Drinfeld trace of a full center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory FrobeniusPairing MonObj
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A] [Simple (RightModules.regular A)]

omit [IsAlgClosed k] in
theorem drinfeldDimension_reverse_algebra :
    (letI := reverseBraiding C; drinfeldDimension k A) = drinfeldDimension k A := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  have n : η[A] ≠ 0 := by
    intro z
    have w := MonObj.one_mul A
    rw [z] at w
    apply id_nonzero (RightModules.regular A)
    apply Monad.Algebra.Hom.ext
    change 𝟙 A = 0
    simpa using congrArg (fun x => (λ_ A).inv ≫ x) w.symm
  obtain ⟨t,e⟩ := (IsMultifusionCategory.semisimple (k := k) A).simple_retraction n
  let : IsIso (toDual t) := isIso_of_simple_regular k
    (fun z => id_nonzero (𝟙_ C) (by rw [← e,z,comp_zero]))
  apply congrArg (quantumDimension k)
  let : IsIso (rightAdjointMate (toDual t)) := (dualIso (asIso (toDual t))).isIso_hom
  apply (cancel_mono (rightAdjointMate (toDual t))).mp
  rw [drinfeld_mate t]
  let comm := RightModules.commutative_reverse A
  let := reverseBraiding C
  exact drinfeld_mate t

end CatLib.FusionCenter

namespace CatLib.FullCenter
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits DualModuleCategory FusionCenter
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] {A : C} [MonObj A] (P : FullCenter A)
local notation "ModA" => RightModules A
local notation "D" => DualModuleCategory C ModA k
local instance (X : C) : PreservesFiniteColimits (actionLeft ModA X) := (actionLeft_exact X).2
local notation "J" => centerAction C ModA k


set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- The central translation reverses the braiding, but this does not
change the Drinfeld trace on the canonical algebra of the dual. -/
theorem drinfeld_trace [Nonempty (SimpleClass (RightModules A))]
    (ss : ∀ m : RightModules A, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A))
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    letI := FusionCategory.center k C
    drinfeldDimension k P.obj = categoricalDimOfIso k s := by
  let := FusionCategory.center k C
  let := RightModules.finiteAbelian k (Mon.mk A)
  let := fusion (C := C) k ss irr
  let := (fusion (C := C) k ss irr).rigid
  let := FusionCategory.center k D
  let (m : ModA) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let i : SimpleClass ModA := Classical.choice inferInstance
  let : (doubleDualAction k C ModA).IsEquivalence :=
    doubleDualIsEquivalence k ss i.rep (Simple.not_isZero _)
  let : (J).IsEquivalence := centerActionIsEquivalenceOfDoubleDual k C ModA
  let : (J).asEquivalence.functor.Monoidal := (inferInstance : (J).Monoidal)
  let : (J).asEquivalence.functor.Linear k := (inferInstance : (J).Linear k)
  let a := FusionCategory.centralInductionAdjunction k D
  let e : (J).obj P.obj ≅ (canonicalAlgebra k D).X := asIso (canonicalComparison k P a)
  let := SimpleClass.fintype k D
  let t := simpleDoubleDualIso (C := D) k
  rw [DualModuleCategory.globalCategoricalDim k ss irr s t,
    ← canonicalAlgebra_drinfeldDimension k t]
  let := canonicalAlgebra_simple_regular k D
  let comm := (canonicalAlgebra_lagrangian k D).1.1.1
  have rev := drinfeldDimension_reverse_algebra k (canonicalAlgebra k D).X
  refine Eq.trans ?_ rev
  let b := centerActionBraided k C ModA
  let := reverseBraiding (Center D)
  rw [← drinfeldDimension_map k (J)]
  exact quantumDimension_conjugate k e _ _ (drinfeldIso_natural e.hom)

end CatLib.FullCenter
