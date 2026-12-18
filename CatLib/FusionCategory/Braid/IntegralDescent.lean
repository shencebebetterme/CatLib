/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:50:25 +08:00
-/
module

public import CatLib.FusionCategory.Braid.CenterDescent
public import CatLib.FusionCategory.Grading.DeligneTowers
public import CatLib.FusionCategory.Grading.WeakSubquotients
public import CatLib.FusionCategory.Grading.WeakIntegrality
public import CatLib.FusionCategory.Dimension.IntegralSubcategory
public import CatLib.FusionCategory.Frobenius.NilpotentSubcategory
public import CatLib.FusionCategory.Witt.IntegralBraided
public import CatLib.FusionCategory.Pointed.BraidImage

/-! # Reduction of the braid image theorem to integral centers -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory DeligneTensorProduct
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

open ArtinBraid
attribute [local instance] fusionProductCategory ClosedSimpleClasses.fusionCategory productBraiding
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)}
  [Category.{u} C] [FusionCategory k C]
local notation "Q" => FusionProduct k C C

theorem integral_part (k : Type*) [Field k] [IsAlgClosed k]
    (C : Type*) [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] :
    IsIntegralFusion (C := (integralClasses k C).Category) k := by
  intro X
  rw [ClosedSimpleClasses.fpDim_obj]
  exact (integralClasses_iff k X.obj).mp X.property

/-- The nonintegral step of Green–Nikshych 7.2 works for centers
without assuming any braiding on the base category. -/
theorem integral_descent [Fintype (SimpleClass (FusionProduct k C C))]
    (weak : IsWeaklyIntegralFusion (C := C) k)
    (fin : PropertyF (Center (integralClasses k Q).Category)) : PropertyF (Center C) := by
  apply center_descent (ofFusion k C C) _ _ fin
  intro i
  let := SimpleClass.fintype k C
  obtain ⟨a,_,ha⟩ := weak.simple_fpDim_sqrt k i.rep
  apply (integralClasses_iff k _).mpr
  exact ⟨a,by rw [fusionProduct_objFPDim,ha,← pow_two,Real.sq_sqrt (Nat.cast_nonneg _),
    Int.cast_natCast]⟩

/-- For the center theorem the integral weakly group-theoretical case suffices. -/
theorem weak_reduction [CharZero k] (weak : IsWeaklyGroupTheoreticalFusion k C)
    (integral : ∀ (A : Type (u+1)) [Category.{u} A] [FusionCategory k A],
      IsWeaklyGroupTheoreticalFusion k A → IsIntegralFusion (C := A) k →
      PropertyF (Center A)) : PropertyF (Center C) := by
  let := SimpleClass.fintype k Q
  apply integral_descent weak.weaklyIntegral
  exact integral _ ((weak.deligne weak).subcategory _) (integral_part k _)

section
variable {B : Type 1} [Category.{0} B] [BraidedFusionCategory ℂ B]

/-- Even for a nonintegral nilpotent braided category, the center has
property F. The integral part of the square is itself braided nilpotent. -/
theorem nilpotent_center (nil : IsNilpotentFusion B) : PropertyF (Center B) := by
  let := SimpleClass.fintype ℂ (FusionProduct ℂ B B)
  apply integral_descent (k := ℂ) nil.weaklyIntegral
  let S := integralClasses ℂ (FusionProduct ℂ B B)
  let := S.fusionCategory
  let : BraidedFusionCategory ℂ S.Category := BraidedFusionCategory.ofExisting ℂ _
  exact (groupTheoretical_of_integral_nilpotent_braided (integral_part ℂ (FusionProduct ℂ B B))
    (S.nilpotent_of_ambient (nil.deligne ℂ nil))).center_propertyF

theorem nilpotent (nil : IsNilpotentFusion B) : PropertyF B := by
  let : (Center.ofBraided B).Faithful := centerOfBraidedFullyFaithful.faithful
  exact PropertyF.of_faithful (Center.ofBraided B) (nilpotent_center nil)
end

end CatLib.DiagonalBraid
