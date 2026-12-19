/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:57:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StageVacuum

/-! # A second central row for stages without a conjugate positive character -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped IntermediateField
open InducedUnit CharacterProjector SelfDualSphericalization
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "e₀" => fusionUnitClass (C := C) ℂ


def PositiveRow (S : ClosedSimpleClasses ℂ C) (p : PivotalStructure C)
    (u : SimpleClass (Center S.Category)) : Prop :=
  let := SimpleClass.fintype ℂ S.Category
  ∃ χ : GrothendieckRing S.Category →+* ℝ,
    (∀ i : SimpleClass S.Category, 0 < χ (GrothendieckRing.of i.rep)) ∧
    HasTransferCharacter (p.restrict S.property.ι) u.rep (Complex.ofRealHom.comp χ)

theorem stage_fp_index (n : ℕ) :
    (F) = (orbitIndex (B) (e₀) n : ℂ) * ((stageCat C n).fpDim : ℂ) := by
  have eq := index_mass (fusionBasedRingData_isFusion (C := C) ℂ).2 Perron.fp_weights (e₀) n
  change _ = _ * mass Perron.f (piece C n (e₀)) at eq
  rw [unit_piece,← stageCat_mem n] at eq
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl I),(stageCat C n).fpDim_eq_sum]
  exact (congrArg Complex.ofReal eq).trans (by rw [Complex.ofReal_mul,Complex.ofReal_natCast]; rfl)

theorem stage_positive (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (n : ℕ) :
    ∃ u : SimpleClass (Center (stageCat C n).Category), PositiveRow (stageCat C n) p u ∧
      (∑ i : I, (localRow (stageCat C n) u i : ℂ) * pivotalDimension ℂ p i.rep) =
        D s / (F) := by
  let S := stageCat C n
  let := SimpleClass.fintype ℂ S.Category
  let := fusionCategory_center ℂ S.Category
  let := SimpleClass.fintype ℂ (Center S.Category)
  let q := p.restrict S.property.ι
  have sphere : q.IsSpherical := hs.restrict S.property.ι
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := S.Category)
  let ψ := Complex.ofRealHom.comp χ
  obtain ⟨u,lines⟩ := character_constituent_lines q sphere (fun _ : Unit => ψ)
    (fun _ _ _ => Subsingleton.elim ..)
  obtain ⟨ev,tr,_⟩ := lines ()
  refine ⟨(u ()).1,⟨χ,pos,tr⟩,?_⟩
  have cd : dualCodegree ψ = (S.fpDim : ℂ) := by
    change dualCodegree ψ = (fusionGlobalFPDim (C := S.Category) ℂ : ℂ)
    rw [ModularDimension.globalFPDim_of_character χ pos]
    simp [dualCodegree,ψ,ModularDimension.character_rightDual χ pos,pow_two]
  have dim : (∑ j : SimpleClass S.Category, pivotalDimension ℂ q j.rep ^ 2) =
      weight C n (e₀) := by
    rw [← stage_dimension S n (stageCat_mem n),S.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ),
      intrinsic_eq_spherical _ q sphere]
  rw [cd,dim,subcategory_dimension] at ev
  have nz : (orbitIndex (B) (e₀) n : ℂ) ≠ 0 := left_ne_zero_of_mul
    ((index_weight s (e₀) n).symm.trans_ne (categoricalDimOfIso_ne_zero ℂ s))
  rw [index_weight s (e₀) n,stage_fp_index n,mul_div_mul_left _ _ nz]
  exact (pivotalDimension_sum_simples ℂ p _).symm.trans ev

theorem moves_ratio (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (σ : A) (mv : ¬ K (n+1) ≤ fixedBy σ)
    (fix : σ (D s / σ (D s)) = D s / σ (D s)) :
    σ (D s / (F)) ≠ D s / (F) := by
  let : FiniteDimensional ℚ (K (n+1)) := finite_stage C _
  have pos : IsTotallyPositiveAlgebraic (σ (D s)) := by
    rw [intrinsic_eq_spherical s p hs]
    exact (dualCodegree_conjugate_pivotal p hs σ.toRingEquiv) ▸
      dualCodegree_totallyPositive (σ.toRingEquiv.toRingHom.comp (pivotalCharacter p))
  have fd := fixed_quotient (intrinsic_mem_stage (n+1) s)
    (categoricalDimOfIso_totallyPositive ℂ s) σ pos fix
  intro e
  apply mv
  rw [field_eq_global p hs n]
  apply adjoin_simple_le_iff.mpr
  rw [map_div₀,fd,div_eq_mul_inv,div_eq_mul_inv] at e
  exact inv_injective (mul_left_cancel₀ (categoricalDimOfIso_ne_zero ℂ s) e)

end CatLib.Frobenius.Tower.OrbitDegree
