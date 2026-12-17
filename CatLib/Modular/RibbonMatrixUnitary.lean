/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:18:44 +08:00
-/
module

public import CatLib.Modular.RibbonModularRelation
public import CatLib.Modular.HopfMatrixUnitary
public import CatLib.FusionCategory.Center.InducedCharactersExist
public import CatLib.FusionCategory.Center.Fusion

/-! # Unitarity of the Hopf matrix from the Gauss sum norm equality -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix
open scoped ComplexConjugate Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [BraidedCategory C]
  [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "g" => ribbonGaussSum r

/-- The positive Hopf-link matrix of a ribbon fusion category is a scalar
multiple of a unitary matrix whenever its Gauss sum attains the full squared
dimension. -/
theorem ribbonMatrix_unitary_of_gauss_mass (gn : g ≠ 0)
    (mass : ∑ i : L, ‖d i‖ ^ 2 = ‖g‖ ^ 2) :
    (r.sMatrix ℂ)ᴴ * r.sMatrix ℂ = ((‖g‖^2 : ℝ) : ℂ) • (1 : Matrix L L ℂ) := by
  classical
  let := FusionCategory.ofExisting ℂ C
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨χ,sep⟩ := InducedUnit.exists_full_character_family r.toBraidingTwist.toPivotal
    (fun i j l => (Linear.homCongr ℂ (Iso.refl l.rep) (β_ i.rep j.rep)).finrank_eq)
  let B := fusionBasedRingData (C := C) ℂ
  let E := (fusionCategorification (C := C) ℂ).ringEquiv
  let pull (f : GrothendieckRing C →+* ℂ) := f.comp E.toRingHom
  have val (f : GrothendieckRing C →+* ℂ) (i : L) :
      pull f (B.basis i) = f (GrothendieckRing.of i.rep) :=
    congrArg f ((fusionCategorification ℂ).on_basis i)
  have distinct : Function.Injective fun i => pull (χ i) := by
    intro i j eq
    by_contra ne
    obtain ⟨l,hl⟩ := sep i j ne
    exact hl (by simpa only [val] using DFunLike.congr_fun eq (B.basis l))
  have dual (i j : L) : pull (χ i) (B.basis (B.dual j)) = star (pull (χ i) (B.basis j)) := by
    rw [val,val]
    let v (l : L) := χ i (GrothendieckRing.of l.rep)
    have hu : v (fusionUnitClass ℂ) = 1 := by
      dsimp only [v]; rw [GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),GrothendieckRing.of_unit,map_one]
    apply fusionCharacter_dual_conj v hu _ j
    intro j k
    dsimp only [v]
    rw [← map_mul,← GrothendieckRing.of_tensor,GrothendieckRing.of_eq_sum_simples ℂ]
    simp [fusionMultiplicity,zsmul_eq_mul]
  refine B.hopfMatrix_unitary (fun i => pull (χ i)) distinct dual (fusionUnitClass ℂ)
    (fusionClassBasis_unit ℂ) (fun i => pull (hopfLinkCharacter r i)) d t (r.sMatrix ℂ) g gn
    (ribbonTwist_norm_one r) ?_ ?_ (sMatrix_swap r) ?_ ?_ mass
  · intro i
    change t (fusionDualClass ℂ i) * d (fusionDualClass ℂ i) = _
    rw [ribbonTwist_dual,ribbonSimpleDimension_dual]
  · intro i j
    rw [val, hopfLinkCharacter_simple, ribbonTrace_id_eq_ribbonSimpleDimension]
    field_simp [ribbonSimpleDimension_ne_zero r i]
  · intro i j
    have coeff (l : L) : B.coeff i j l = (fusionMultiplicity ℂ i.rep j.rep l.rep : ℤ) :=
      fusionClassBasis_mul_coeff ℂ i j l
    simpa only [coeff, Int.cast_natCast, ← mul_assoc, ribbonTrace_id_eq_ribbonSimpleDimension]
      using (sMatrix_balancing_sum r i j).symm
  · intro i
    simp only [val, hopfLinkCharacter_simple, ribbonTrace_id_eq_ribbonSimpleDimension]
    change (∑ j, (r.sMatrix ℂ i j / d i) * (t j * d j)) = g / t i
    have dn := ribbonSimpleDimension_ne_zero r i
    have tn : t i ≠ 0 := fun h => by have eq := ribbonTwist_norm_one r i; simp [h] at eq
    have sum : (∑ j, (r.sMatrix ℂ i j / d i) * (t j * d j)) =
        (∑ j, r.sMatrix ℂ i j * t j * d j) / d i := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [sum,div_eq_div_iff dn tn,mul_comm]
    simpa only [ribbonGaussSum, ribbonTrace_id_eq_ribbonSimpleDimension] using
      sMatrix_twist_dimension_sum r i

end CatLib.FusionCenter
