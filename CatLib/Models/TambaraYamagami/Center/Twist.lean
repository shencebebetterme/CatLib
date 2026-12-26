/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:27:36 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Center.Closure
public import CatLib.FusionCategory.Witt.Positive

/-! # Twists of the Tambara–Yamagami center in the lens-space convention -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Double
open Label CategoryTheory MonoidalCategory Bicharacter Lens FusionCenter IsSymmetricBicharacter
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [LinearOrder A] [Fintype A]
    (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ]
local notation "C" => Category χ τ
local notation "Z" => Center (Category χ τ)
local notation "d" => (Real.sqrt (Fintype.card A) : ℂ)

local instance braidedFusionTwist : BraidedFusionCategory ℂ Z := BraidedFusionCategory.ofExisting ℂ _

theorem positive : ∃ r : RibbonStructure Z, PositiveRibbon r := by
  let := SimpleClass.fintype ℂ (Z)
  apply pseudoUnitary_iff_positiveRibbon.mp
  apply IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
  refine ⟨(2 * (Fintype.card A : ℤ))^2,?_⟩
  rw [globalFPDim_center,globalFPDim]
  push_cast
  rfl

variable {χ τ} {r : RibbonStructure (Center (Category χ τ))} (hr : PositiveRibbon r)
include hr

/-- The surgery convention uses the inverse of the twist for the half-braiding
X ⊗ Y → Y ⊗ X. The closed crossing computes it without a choice of pivot. -/
theorem inverse_twist (l : Labels χ) :
    (twistScalar ℂ r (label χ τ l))⁻¹ * weight χ l =
      ∑ a ∈ (crossing χ τ l).support.toFinset, term χ τ l a := by
  let U := obj χ τ l
  let t := twistScalar ℂ r (label χ τ l)
  have tw : r.θ.hom.app U = t • 𝟙 U := by
    let e := SimpleClass.repOfIso U
    apply (cancel_epi e.hom).mp
    have natural := r.θ.hom.naturality e.hom
    change e.hom ≫ r.θ.hom.app U = r.θ.hom.app (SimpleClass.of U).rep ≫ e.hom at natural
    rw [natural, ← twistScalar_smul_id ℂ r (SimpleClass.of U),
      Linear.smul_comp,Linear.comp_smul,Category.id_comp e.hom,Category.comp_id e.hom]
    rfl
  have eq := scalar_twist_closure r U (Uᘁ) tw
  rw [hr.dimension,closed_sum χ τ l,fpDim,smul_smul] at eq
  let : Simple (𝟙_ Z) := FusionCategory.simpleUnit ℂ
  have h := smul_left_injective ℂ (id_nonzero (𝟙_ Z)) eq
  have nz : t ≠ 0 := by
    intro z
    have u := r.θ.hom_inv_id_app U
    rw [tw,z,zero_smul,Limits.zero_comp] at u
    exact id_nonzero U u.symm
  rw [← h,inv_mul_cancel_left₀ nz]

theorem single_twist (a : A) (b : Bool) :
    (twistScalar ℂ r (label χ τ (.inl (a,b))))⁻¹ = (χ a a : ℂ)⁻¹ := by
  have t := inverse_twist hr (.inl (a,b))
  rw [support_single] at t
  simpa [weight,term,crossing,EvenData.crossing,EvenData.scalar,single,dual,
    map_neg_right (χ := χ)] using t

theorem pair_twist (p : {p : A × A // p.1 < p.2}) :
    (twistScalar ℂ r (label χ τ (.inr (.inl p))))⁻¹ = (χ p.val.1 p.val.2 : ℂ)⁻¹ := by
  have t := inverse_twist hr (.inr (.inl p))
  rw [support_pair] at t
  apply mul_right_cancel₀ (two_ne_zero (α := ℂ))
  simpa [weight,term,crossing,EvenData.crossing,EvenData.scalar,pair,dual,
    map_neg_right (χ := χ),IsSymmetricBicharacter.symm (χ := χ) p.val.2 p.val.1,
    p.property.ne,mul_two] using t

theorem defect_twist (q : Refinements χ) (b : Bool) :
    (twistScalar ℂ r (label χ τ (.inr (.inr (q,b)))))⁻¹ * (d) =
      τ⁻¹ * signed (square χ τ q) b := by
  have t := inverse_twist hr (.inr (.inr (q,b)))
  rw [support_defect] at t
  simpa [weight,term,crossing,OddData.crossing,OddData.scalar,defectData,dual,q.property.zero] using t

end CatLib.TambaraYamagami.Double
