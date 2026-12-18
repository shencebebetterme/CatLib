/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:28:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SelfDualExchange
public import CatLib.FusionCategory.Grading.TensorOrder

/-! # Reduction to self-dual simples with a spherical pivot

The order-two exchange and the balanced cover have different roles.
Exchange preserves the square of the quotient exactly. The cover
costs a fixed factor four, removed by taking Deligne powers first.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

def SelfDualSphericalTest : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C), p.IsSpherical →
    ∀ (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
      (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X), Nonempty (X ≅ Xᘁ) →
        IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u)

namespace DeligneExchange
open BalancedCover
open scoped CatLib.BalancedCover.Cover

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]

def liftSelfDual [Fintype (SimpleClass C)] (i : SimpleClass C) (e : i.rep ≅ i.repᘁ) :
    positive C i ≅ (positive C i)ᘁ :=
  SphericalCover.isoMk e (by
    change e.hom ≫ (rightDual C (positive C i)).lift.1.hom =
      (BalancedCover.comparison (C := C)).hom.app i.rep ≫ (doubleDual C).map e.hom
    rw [rightDual_component]
    erw [← comparison_mate i.rep]
    exact BalancedCover.comparison.hom.naturality e.hom)

theorem four_mul_selfDual (test : SelfDualSphericalTest)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X) (e : X ≅ Xᘁ) :
    IsIntegral ℤ (4 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u)) := by
  let := SimpleClass.fintype ℂ C
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  let i := SimpleClass.of X
  let a := SimpleClass.repOfIso X
  let b : i.rep ≅ i.repᘁ := a ≪≫ e ≪≫ dualIso a
  let : Simple (positive C i) := Simple.of_iso (positiveRepIso C i).symm
  let p := coverPivotal C
  let hs := coverPivotal_spherical C
  let t := simpleDoubleDualIso (C := Cover C) ℂ
  have hi := test (Cover C) p hs t (positive C i) (p.iso.app _) ⟨liftSelfDual i b⟩
  have sq : pivotalDimension ℂ p (positive C i) ^ 2 = squaredNormOfIso ℂ u := by
    rw [← squaredNormOfIso_congr ℂ a (s i) u,coverPivotal_dimension,
      squaredNormOfIso_independent ℂ (s i) (BalancedCover.comparison.app i.rep)]
    exact (squaredNorm_of_balanced ℂ (balanced_simple i.rep)).symm
  rw [intrinsic_eq_spherical t p hs,squaredNorm_eq_pivotal_sq p hs,sq,
    globalPivotalDimension_twice C _ (coverPivotal_dimension C) s,mul_pow,mul_div_assoc] at hi
  norm_num at hi
  exact hi

theorem four_mul (test : SelfDualSphericalTest)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (i : SimpleClass C) :
    IsIntegral ℤ (4 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i))) := by
  by_cases h : Nonempty (i.rep ≅ i.repᘁ)
  · exact four_mul_selfDual test s i.rep (s i) h.some
  obtain ⟨A,c,f,t,Y,sy,v,⟨e⟩,eq⟩ := realize_square C s i h
  have a := four_mul_selfDual test t Y v e
  rw [eq] at a
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [mul_pow,sq (4 : ℂ),mul_assoc]
  exact (show IsIntegral ℤ (4 : ℂ) by exact_mod_cast (isIntegral_natCast (B := ℂ) 4)).mul a

end DeligneExchange

theorem divisibility_of_selfDual_spherical (test : SelfDualSphericalTest)
    (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C := by
  apply divisibility_of_standard _ C
  intro E _ _ s X _ u
  let i := SimpleClass.of X
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s i) u]
  apply isIntegral_of_integral_four_mul_pow
  intro n hn
  obtain ⟨A,c,f,t,j,dim,norm⟩ := exists_deligne_power ℂ s i n hn
  have hc := DeligneExchange.four_mul test t j
  rw [dim,norm,← pow_mul,mul_comm n,pow_mul,← div_pow] at hc
  exact hc

theorem selfDual_spherical_test_iff : SelfDualSphericalTest ↔
    ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C], Divisibility C :=
  ⟨fun h C _ _ => divisibility_of_selfDual_spherical h C,
    fun all C _ _ _ _ _ s X _ u _ => all C s X u⟩

end CatLib.Frobenius
