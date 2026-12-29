/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:23:40 +08:00
-/
module

public import CatLib.Classification.RankFive.PerronOrbit
public import CatLib.Classification.RankFive.SmallProducts
public import CatLib.FusionCategory.Codegree.ColumnSeparation
public import CatLib.FusionCategory.Indicators.PerronWeight

/-! # The full orbit in quintic degree

In the setting of Palcoux, *Grothendieck rings of complex fusion
categories, rank 5*, §14.2 (pp. 28–29), the Perron orbit exhausts
the rows. Hence the five dimensions are distinct and the indicator
sum cannot be the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector
  Codegree InducedUnit Frobenius.Tower.OrbitDegree Finset
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "A" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)

namespace PerfectQuintic
variable (rank : Fintype.card (SimpleClass C) = 5)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (deg : Module.finrank ℚ (dimensionField C) = 5)

include rank irr deg

theorem full (χ : R) : ∃ σ : A, σ.toRingHom.comp d = χ := by
  let := Fintype.ofEquiv _ (rowEquiv rank)
  have h : rowOrbit d = univ :=
    eq_univ_of_card _ (by rw [card_perron_rows rank irr, deg, row_card rank])
  exact (mem_rowOrbit _ _).mp (by rw [h]; exact mem_univ _)

theorem dimensions_distinct :
    Function.Injective (fun i : SimpleClass C => fusionFPDim ℂ i.rep) := by
  intro i j eq
  apply (independent_columns (rowEquiv rank) (rowEquiv rank).injective).injective
  funext k
  obtain ⟨σ, h⟩ := full rank irr deg (rowEquiv rank k)
  simp only [← h, RingHom.comp_apply, fusionFPCharacter_of,
    show fusionFPDim ℂ i.rep = fusionFPDim ℂ j.rep from eq]

theorem self_dual (i : SimpleClass C) : fusionDualClass ℂ i = i :=
  dimensions_distinct rank irr deg (SmallGenerator.dim_dual i)

private theorem signs (p : PivotalStructure C) (i : SimpleClass C) :
    secondIndicator p i.rep = 1 ∨ secondIndicator p i.rep = -1 := by
  apply secondIndicator_selfDual
  exact eqToIso (congrArg SimpleClass.rep (self_dual rank irr deg i).symm) ≪≫
    fusionDualClassRepIso ℂ i

theorem indicator_not_unit (p : PivotalStructure C) :
    (∑ i : I, secondIndicator p i.rep * (fusionFPDim ℂ i.rep : ℂ)) ≠ 1 := by
  intro eq
  let a (i : I) := secondIndicator p i.rep
  let b (i : I) : ℂ := if i = o then 1 else 0
  have fixed (σ : A) (i : I) : σ (a i) = a i := by
    rcases signs rank irr deg p i with z | z <;> simp [a, z]
  have vals : a = b := by
    refine coefficients_eq (rowEquiv rank) (rowEquiv rank).injective a b fun j => ?_
    have right : ∑ i, b i * (rowEquiv rank j) (GrothendieckRing.of i.rep) = 1 := by
      simp [b, ite_mul, row_unit]
    rw [right]
    obtain ⟨σ, e⟩ := full rank irr deg (rowEquiv rank j)
    have t := congrArg σ (show ∑ i : I, a i * (fusionFPDim ℂ i.rep : ℂ) = 1 from eq)
    simp only [map_sum, map_mul, fixed, map_one] at t
    simp only [← e, RingHom.comp_apply, fusionFPCharacter_of]
    exact t
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, ne⟩ := exists_ne o
  have z : secondIndicator p i.rep = 0 := by simpa [a, b, ne] using congrFun vals i
  rcases signs rank irr deg p i with h | h <;> simp [z] at h

end PerfectQuintic
end CatLib.RankFive
