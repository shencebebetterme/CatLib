/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:36:58 +08:00
-/
module

public import CatLib.FusionCategory.Witt.IntegralBraided
public import CatLib.FusionCategory.Grading.FusionQuotients
public import CatLib.FusionCategory.Grading.PrimePowerCenter
public import CatLib.FusionCategory.Grading.PrimePowerDescent
public import CatLib.TensorCategory.Center.Dominance

/-! # Integral prime-power dimension (EGNO 9.14.16)

The center has prime-power dimension and is integral. Apply 9.14.15 to
the center and 9.7.9 directly to its dominant forgetful tensor functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BlockMorita FusionCenter
open scoped CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u v w
section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
    {D : Type w} [Category.{v} D] [FusionCategory k D]

/-- EGNO 9.7.9, specialized to a dominant functor with a fusion target. -/
theorem IsGroupTheoreticalFusion.quotient (h : IsGroupTheoreticalFusion k D)
    (F : D ⥤ C) [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (dom : IsDominant F) :
    IsGroupTheoreticalFusion k C := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let p := Retract.refl (𝟙_ C)
  let := blockFusion k p
  obtain ⟨P, pt, e⟩ := h.quotient_diagonal p F dom
  exact groupTheoretical_of_pointedPartner pt
    ((HaveEquivalentCenters.unitBlock (C := C) (k := k)).symm.trans e)

/-- Any integral fusion category whose center is nilpotent is group-theoretical. -/
theorem groupTheoretical_of_integral_nilpotent_center (integral : IsIntegralFusion (C := C) k)
    (nil : IsNilpotentFusion (Center C)) : IsGroupTheoreticalFusion k C := by
  let : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _
  let := isTensorFunctor_of_fusion k (Center.forget C)
  have gt := groupTheoretical_of_integral_nilpotent_braided (k := k) (C := Center C)
    (integral_center (k := k) (C := C) integral) nil
  exact gt.quotient (Center.forget C) (CentralEnd.dominant_forget k)

end

/-- EGNO 9.14.16 over an algebraically closed field of characteristic zero. -/
theorem groupTheoretical_of_integral_primePower_over (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category.{0} C] [FusionCategory k C] {p n : ℕ} (hp : p.Prime)
    (integral : IsIntegralFusion (C := C) k)
    (dim : fusionGlobalFPDim (C := C) k = ((p ^ n : ℕ) : ℝ)) : IsGroupTheoreticalFusion k C := by
  apply groupTheoretical_of_integral_nilpotent_center integral
  apply nilpotent_of_primePower_of_charZero k (n := n * 2) hp
  simp only [globalFPDim_center k, dim, pow_mul, Nat.cast_pow]

/-- The complex specialization also allows arbitrary hom universes. -/
theorem groupTheoretical_of_integral_primePower {C : Type*} [Category* C] [FusionCategory ℂ C]
    {p n : ℕ} (hp : p.Prime) (integral : IsIntegralFusion (C := C) ℂ)
    (dim : fusionGlobalFPDim (C := C) ℂ = ((p ^ n : ℕ) : ℝ)) : IsGroupTheoreticalFusion ℂ C :=
  groupTheoretical_of_integral_nilpotent_center integral (nilpotent_center_of_primePower hp dim)

end CatLib
