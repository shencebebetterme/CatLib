/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:26:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Statements
public import CatLib.FusionCategory.Frobenius.DeligneNorm
public import CatLib.FusionCategory.Frobenius.Transport
public import CatLib.FusionCategory.Sphericalization.BalancedSignedRing
public import CatLib.NumberTheory.PowerBounded

/-! # From spherical divisibility to intrinsic divisibility

Section 1.3 of Burciu and Palcoux, Hexagon 2612.01644v2. First take a Deligne power,
then sphericalize once. This order makes the factor `4` in the denominator
estimate independent of the exponent, including at places above two.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false

section Powers
attribute [local instance] fusionProductCategory
universe u

/-- For each positive `n`, realize the intrinsic dimensions `D^n` and `(|X|²)^n`
on an actual fusion category and a simple object, by iterated Deligne product. -/
theorem exists_deligne_power (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)}
    [Category.{u} C] [FusionCategory k C]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (i : SimpleClass C)
    (n : ℕ) (hn : 0 < n) :
    ∃ (E : Type (u+1)) (_ : Category.{u} E) (_ : FusionCategory k E)
      (t : ∀ j : SimpleClass E, j.rep ≅ (doubleDual E).obj j.rep) (j : SimpleClass E),
      categoricalDimOfIso k t = categoricalDimOfIso k s ^ n ∧
      squaredNormOfIso k (t j) = squaredNormOfIso k (s i) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨C, inferInstance, inferInstance, s, i, (pow_one _).symm, (pow_one _).symm⟩
  | succ n _ ih =>
    obtain ⟨E, c, f, t, j, ht, hj⟩ := ih
    let Q := FusionProduct k E C
    let := FiniteAbelianCategory.finite_simples (k := k) (C := Q)
    let := Fintype.ofFinite (SimpleClass Q)
    let w := simpleDoubleDualIso (C := Q) k
    refine ⟨Q, inferInstance, inferInstance, w, pairClasses k E C (j,i), ?_, ?_⟩
    · rw [categoricalDim_deligne k t s w, ht, pow_succ]
    · rw [squaredNorm_pair k j i (t j) (s i) w, hj, pow_succ]

end Powers

section Cover
open BalancedCover
open scoped CatLib.BalancedCover.Cover
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Squaring divisibility on the positive simple lift gives the integral
multiple `4 * (D² / |X|²)` downstairs. -/
theorem integral_four_mul_of_cover [Fintype (SimpleClass (Cover C))]
    (h : SphericalDivisibility (coverPivotal C))
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (i : SimpleClass C) :
    IsIntegral ℤ (4 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i))) := by
  let : Simple (positive C i) := Simple.of_iso (positiveRepIso C i).symm
  have sq : pivotalDimension ℂ (coverPivotal C) (positive C i) ^ 2 = squaredNormOfIso ℂ (s i) := by
    rw [coverPivotal_dimension, squaredNormOfIso_independent ℂ (s i) (comparison.app i.rep)]
    exact (squaredNorm_of_balanced ℂ (balanced_simple i.rep)).symm
  have integral := (h (positive C i)).pow 2
  rw [globalPivotalDimension_twice C _ (coverPivotal_dimension C) s, div_pow, sq,
    mul_pow, mul_div_assoc] at integral
  norm_num at integral
  exact integral

end Cover

/-- The spherical assertion for all complex fusion categories in the standard
universes. This is the remaining mathematical input to the reduction. -/
def AllSphericalDivisibility : Prop :=
  ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
    (p : PivotalStructure E), p.IsSpherical → SphericalDivisibility p

open scoped CatLib.BalancedCover.Cover in
private theorem integral_four_mul_of_spherical (h : AllSphericalDivisibility)
    {E : Type 1} [Category.{0} E] [FusionCategory ℂ E]
    (t : ∀ j : SimpleClass E, j.rep ≅ (doubleDual E).obj j.rep) (j : SimpleClass E) :
    IsIntegral ℤ (4 * (categoricalDimOfIso ℂ t ^ 2 / squaredNormOfIso ℂ (t j))) := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := E)
  let := Fintype.ofFinite (SimpleClass E)
  let := Fintype.ofEquiv (Bool × SimpleClass E) (BalancedCover.simpleClasses E)
  exact integral_four_mul_of_cover (C := E)
    (h (BalancedCover.Cover E) (BalancedCover.coverPivotal E) (BalancedCover.coverPivotal_spherical E)) t j

/-- Applying the spherical assertion to the covers of all Deligne powers
removes the factor `4` by finite-place amplification. -/
theorem divisibility_of_spherical_standard (h : AllSphericalDivisibility)
    (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] : Divisibility C := by
  intro s X _ u
  let i := SimpleClass.of X
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s i) u]
  apply isIntegral_of_integral_four_mul_pow
  intro n hn
  obtain ⟨E, c, f, t, j, hE, hj⟩ := exists_deligne_power ℂ s i n hn
  have hc := integral_four_mul_of_spherical h t j
  rw [hE, hj, ← pow_mul, mul_comm n, pow_mul, ← div_pow] at hc
  exact hc

/-- Theorem 1.1 in arbitrary universes, conditional only on the spherical
case in the standard universes. -/
theorem divisibility_of_spherical (h : AllSphericalDivisibility)
    (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C :=
  divisibility_of_standard (divisibility_of_spherical_standard h) C

end CatLib.Frobenius
