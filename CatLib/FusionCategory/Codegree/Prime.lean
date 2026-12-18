/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:20:22 +08:00
-/
module

public import CatLib.Modular.PrimeDimension.Modular
public import CatLib.FusionCategory.Codegree.Rank
public import CatLib.FusionCategory.Codegree.Squarefree
public import CatLib.FusionCategory.Dimension.Casimir
public import CatLib.FusionCategory.OddSquarefree.Transparent
public import CatLib.FusionCategory.Dimension.BurnsideSymmetric
public import CatLib.Modular.MugerCriterion

/-! # Braided categories of prime categorical dimension -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option maxHeartbeats 1500000

theorem absNorm_nat (n : ℕ) : absNorm (n:ℂ) = n := by
  have min : minpoly ℤ (n:ℂ) = Polynomial.X - Polynomial.C (n:ℤ) := by
    simpa using (minpoly.eq_X_sub_C_of_algebraMap_inj (n:ℤ) (Int.cast_injective (α := ℂ)))
  simp [absNorm,min]

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {p : ℕ} (hp : p.Prime)

include hp

/-- In the degenerate case a nontrivial transparent sector already accounts
for the entire rank budget. This step needs no choice of pivotal structure. -/
theorem prime_degenerate (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (dim : categoricalDimOfIso ℂ s = (p:ℂ)) (deg : ¬ IsMugerNondegenerate C) :
    IsPointedTensorCategory (C := C) := by
  let Z := (⊤ : ClosedSimpleClasses ℂ C).centralizer
  have large : 1 < Z.fpDim := by
    have ne : Z ≠ ClosedSimpleClasses.trivial ℂ :=
      mt (isMugerNondegenerate_iff_centralizer_top ℂ).mpr deg
    simpa only [fpDim_trivial] using strictMono_fpDim (lt_of_le_of_ne Z.trivial_le ne.symm)
  let := Z.symmetryOfTransparent le_rfl
  let := SimpleClass.fintype ℂ Z.Category
  obtain ⟨m,hm⟩ := (integral_of_symmetric_over (C := Z.Category) ℂ).isWeaklyIntegral ℂ
  change Z.fpDim = (m:ℝ) at hm
  have hi : 1 < m := by exact_mod_cast large.trans_eq hm
  have val : Z.fpDim = (m.toNat:ℝ) :=
    hm.trans (by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ m)).symm)
  have dvd : m.toNat ∣ p := by
    apply dvd_of_integral_natCast_div (K := ℂ) (by omega)
    have a := dimension_div_perron s
    rw [dim] at a
    have b := relativeIndex_integral (le_top : Z ≤ ⊤)
    rw [fpDim_top,val] at b
    have c : IsIntegral ℤ ((fusionGlobalFPDim (C := C) ℂ:ℂ) / (m.toNat:ℂ)) := by
      simpa using b.map Complex.ofRealHom.toIntAlgHom
    have nz := Complex.ofReal_ne_zero.mpr (fusionGlobalFPDim_pos (C := C)).ne'
    simpa only [div_mul_div_cancel₀ nz] using a.mul c
  have eq : m.toNat = p := (Nat.dvd_prime hp).mp dvd |>.resolve_left (by omega)
  rw [eq] at val
  have top : Z = ⊤ := by
    by_contra ne
    have a := Z.rank_lt_of_lt_top (lt_top_iff_ne_top.mpr ne)
    have z := (pointed_iff_globalFPDim_eq_rank ℂ (C := Z.Category)).mp
      (FusionGrading.pointed_of_prime_globalFPDim hp val)
    change Z.fpDim = _ at z
    have b : Fintype.card (SimpleClass Z.Category) = p := by exact_mod_cast z.symm.trans val
    have e := rank_le_norm s
    rw [dim,absNorm_nat] at e
    omega
  rw [top,fpDim_top] at val
  exact FusionGrading.pointed_of_prime_globalFPDim hp val

theorem prime_braided (r : RibbonStructure C)
    (dim : (∑ i : SimpleClass C, ribbonSimpleDimension r i ^ 2) = (p:ℂ)) :
    IsPointedTensorCategory (C := C) ∨
    (p = 5 ∧ Fintype.card (SimpleClass C) = 4 ∧ r.IsModular ℂ ∧
      (Finset.univ.filter fun i : SimpleClass C => ‖ribbonSimpleDimension r i‖^2 = 1).card = 2) := by
  by_cases nd : IsMugerNondegenerate C
  · have mod := (r.isModular_iff_isMugerNondegenerate).mpr nd
    exact (prime_modular r mod hp dim).imp_right fun ⟨a,b,c⟩ => ⟨a,b,mod,c⟩
  let P := r.toBraidingTwist.toPivotal
  exact .inl (prime_degenerate hp (fun i => P.iso.app i.rep)
    ((intrinsic_eq_spherical _ P r.isSpherical).trans dim) nd)

end CatLib.Codegree
