/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:14:05 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Criterion
public import CatLib.FusionCategory.CondensationInduction
public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.TensorCategory.Condensation.FreeCentral

/-! # Pivots on the fusion category of all right modules

We use the negative tensor product, given by the left action
`c_{M,A}⁻¹ ≫ ρ_M`. The central induction is fully faithful for a
nondegenerate ambient category.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter CentralCondensation PivotalDescent
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (A : C) [mA : MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure C) (nd : IsMugerNondegenerate C)

/-- The canonical braided lift of the free right module functor, in the
negative convention for the tensor product. -/
abbrev lift :
    letI := RightModules.negativeFusion ℂ A h
    C ⥤ Center (RightModules A) :=
  letI := h.1.1
  let comm := RightModules.commutative_reverse A
  letI := reverseBraiding C
  letI := comm
  induction A

local notation "J" => lift A h
local notation "U" => Monad.forget (rightModuleMonad A)

def adj :
    letI := RightModules.negativeFusion ℂ A h
    (J ⋙ Center.forget (RightModules A)) ⊣ U := by
  let := h.1.1
  let comm := RightModules.commutative_reverse A
  let := reverseBraiding C
  let := comm
  exact (RightModules.freeAdjunction A).ofNatIsoLeft (inductionForgetIso A).symm

theorem dominant :
    letI := RightModules.negativeFusion ℂ A h
    ∀ M : RightModules A, ∃ X, Nonempty (Retract M ((J).obj X).1) := by
  let := h.1.1
  let comm := RightModules.commutative_reverse A
  let := reverseBraiding C
  let := comm
  intro M
  let i := (RightModules.nonempty_freeRetract h.1.2 M).some
  exact ⟨M.A, ⟨i.trans (Retract.ofIso ((inductionForgetIso A).symm.app M.A))⟩⟩

def fullyFaithful :
    letI := RightModules.negativeFusion ℂ A h
    (J).FullyFaithful := by
  let := h.1.1
  let comm := RightModules.commutative_reverse A
  let nr := nondegenerate_reverse nd
  let := reverseBraiding C
  let := comm
  let := RightModules.rigid ℂ A h.1.2
  exact inductionFullyFaithful ℂ A nr h.2

theorem linear :
    letI := RightModules.negativeFusion ℂ A h
    (J).Linear ℂ := by
  let := h.1.1
  let comm := RightModules.commutative_reverse A
  let := reverseBraiding C
  let := comm
  let := RightModules.rigid ℂ A h.1.2
  exact inductionLinear ℂ A

theorem additive :
    letI := RightModules.negativeFusion ℂ A h
    (J).Additive := by
  let := h.1.1
  let comm := RightModules.commutative_reverse A
  let := reverseBraiding C
  let := comm
  let := RightModules.rigid ℂ A h.1.2
  exact inductionAdditive ℂ A

@[instance_reducible] def braided :
    letI := RightModules.negativeFusion ℂ A h
    (J).Braided := by
  let := h.1.1
  let comm := RightModules.commutative_reverse A
  let := reverseBraiding C
  let := comm
  exact inductionBraided A

include nd in
/-- The untwisted algebra case gives a spherical structure on the
category of all right modules, with the prescribed central twist. -/
theorem spherical (ht : r.θ.hom.app A = 𝟙 A) :
    letI := RightModules.negativeFusion ℂ A h
    ∃ p : PivotalStructure (RightModules A), p.IsSpherical ∧ Induces J r.toBraidingTwist p := by
  let := RightModules.negativeFusion ℂ A h
  let := braided A h
  let := additive A h
  let := linear A h
  let := (fullyFaithful A h nd).full
  let := (fullyFaithful A h nd).faithful
  have ht' : FixesUnit J r.toBraidingTwist :=
    (fixesUnit_iff J U (adj A h) r.toBraidingTwist).mpr ht
  obtain ⟨p, hp⟩ := (exists_induced_iff J r.toBraidingTwist (dominant A h)).mpr ht'
  refine ⟨p, (isSpherical_iff_slope p).mpr ?_, hp⟩
  have e := (PivotalDescent.slope_pow_iff J r.toBraidingTwist p hp (dominant A h) 1).mpr
    ((pivotalSlopeAut_pow_eq_one_iff _ _).mpr (by
      simpa only [pow_one] using (isSpherical_iff_slope _).mp r.isSpherical))
  simpa only [pow_one] using e

include nd in
/-- All slope orders, prior to taking the minimum in the modular criterion. -/
theorem slopeOrders [Fintype (SimpleClass C)] :
    letI := RightModules.negativeFusion ℂ A h
    Set.range (slopeOrder (C := RightModules A)) =
      {m | ∃ g : (Skeleton C)ˣ, rowSum ℂ r A g ≠ 0 ∧ orderOf (g ^ 2) = m} := by
  let := RightModules.negativeFusion ℂ A h
  let := braided A h
  let := additive A h
  let := linear A h
  let := (fullyFaithful A h nd).full
  let := (fullyFaithful A h nd).faithful
  let : MonObj ((U).obj (𝟙_ (RightModules A))) := mA
  exact PivotalDescent.slopeOrders J (dominant A h) r nd U (adj A h) h

end CatLib.ModularHeight
