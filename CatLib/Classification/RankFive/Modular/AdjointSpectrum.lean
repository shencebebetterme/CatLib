/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:32:09 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointPhases
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import CatLib.Modular.CrossingSpectrum
public import CatLib.Modular.RibbonModularRelation
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination

/-! # Rigidity of the two crossings for the adjoint A₂ rule

Taking the trace of the normalized crossing leaves two sign choices.
Reality of the categorical dimensions fixes one. The cubic dimension
relation fixes the other and rules out the trivial twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The sign on the dual channel cannot be positive. It would make
the real number `x - 1` purely imaginary. -/
private theorem dual_sign {q a b x : ℂ} (hq : ‖q‖ = 1) (hx : conj x = x)
    (p : x ^ 3 - 2 * x ^ 2 - x + 1 = 0)
    (ha : a ^ 2 = (q ^ 3) ^ 2) (hb : b ^ 2 = (q ^ 4) ^ 2)
    (e : q ^ 2 = (x - 1) * a + b) : b = -(q ^ 4) := by
  refine (eq_or_eq_neg_of_sq_eq_sq b _ hb).resolve_left ?_
  rintro rfl
  have nz : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; exact one_ne_zero)
  have diff : x - 1 = q⁻¹ - q ∨ x - 1 = -(q⁻¹ - q) := by
    rcases eq_or_eq_neg_of_sq_eq_sq a _ ha with rfl|rfl
    · left
      apply mul_right_cancel₀ (pow_ne_zero 3 nz)
      rw [sub_mul (q⁻¹),show q⁻¹ * q ^ 3 = q ^ 2 by rw [pow_succ',inv_mul_cancel_left₀ nz]]
      linear_combination -e
    · right
      apply mul_right_cancel₀ (pow_ne_zero 3 nz)
      rw [neg_mul,sub_mul (q⁻¹),show q⁻¹ * q ^ 3 = q ^ 2 by rw [pow_succ',inv_mul_cancel_left₀ nz]]
      linear_combination e
  have c : conj (q⁻¹ - q) = -(q⁻¹ - q) := by
    rw [map_sub,map_inv₀,← Complex.inv_eq_conj hq,inv_inv,neg_sub]
  have y : x = 1 := by
    rcases diff with h|h <;> have j := congrArg conj h
    · rw [map_sub,hx,map_one,c] at j
      linear_combination (h + j) / 2
    · rw [map_sub,hx,map_one,map_neg,c,neg_neg] at j
      linear_combination (h + j) / 2
  norm_num [y] at p

private theorem signs {q a b x : ℂ} (hq : ‖q‖ = 1) (hx : conj x = x) (u : q ^ 7 = 1)
    (p : x ^ 3 - 2 * x ^ 2 - x + 1 = 0)
    (ha : a ^ 2 = q ^ 6) (hb : b ^ 2 = q)
    (e : q ^ 2 = (x - 1) * a + b) :
    a = q ^ 3 ∧ b = -(q ^ 4) ∧ x = 1 + q + q⁻¹ ∧ IsPrimitiveRoot q 7 := by
  have nz : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; exact one_ne_zero)
  have aa : a ^ 2 = (q ^ 3) ^ 2 := by rw [← pow_mul]; exact ha
  have bb : b = -(q ^ 4) := dual_sign hq hx p aa (by
    rw [← pow_mul, show 4*2 = 7+1 by decide,pow_succ q 7,u,one_mul,hb]) e
  rw [bb] at e
  have s : a = q ^ 3 := by
    refine (eq_or_eq_neg_of_sq_eq_sq a _ aa).resolve_right ?_
    rintro rfl
    have d : (x - 1) * q = -(1 + q ^ 2) := by
      apply mul_right_cancel₀ (pow_ne_zero 2 nz)
      linear_combination e
    have t : ((x-1)*q)^3 + ((x-1)*q)^2*q - 2*((x-1)*q)*q^2 - q^3 = 0 := by
      linear_combination q^3 * p
    rw [d] at t
    have : (1 : ℂ) = 0 := by linear_combination (-((q + 1) * t) - u) / 2
    exact one_ne_zero this
  have xq : x = 1 + q + q⁻¹ := by
    rw [s] at e
    apply mul_right_cancel₀ (pow_ne_zero 3 nz)
    rw [add_mul,show q⁻¹ * q ^ 3 = q ^ 2 by rw [pow_succ',inv_mul_cancel_left₀ nz]]
    linear_combination -e
  refine ⟨s,bb,xq,isPrimitiveRoot_of_mem_nthRootsFinset (by decide)
    ((Polynomial.mem_nthRootsFinset (by decide) _).mpr u) ?_⟩
  rintro rfl
  norm_num [xq] at p

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule) (r : RibbonStructure C)
local notation "q" => twistScalar ℂ r (e 3)
local notation "d" => ribbonSimpleDimensionOver ℂ r
local notation "X" => SimpleClass.rep (e 3)

include h

theorem multiplicity (i j : Fin 5) :
    fusionMultiplicity ℂ (e i).rep X (e j).rep = rule i 3 j :=
  congrFun (congrFun (congrFun h i) 3) j

/-- There is no positivity or modularity hypothesis. -/
theorem spectrum : CrossingEigenvalue ℂ r (e 3) (e 2) (q ^ 3) ∧
    CrossingEigenvalue ℂ r (e 3) (e 4) (-(q ^ 4)) ∧
    d (e 3) = 1 + q + q⁻¹ ∧ IsPrimitiveRoot q 7 := by
  let := Fintype.ofEquiv (Fin 5) e
  obtain ⟨z,hz,hs,trace⟩ := crossing_spectrum ℂ r (e 3) (by
    intro j
    obtain ⟨a,rfl⟩ := e.surjective j
    rw [multiplicity h]
    exact (by decide : ∀ a, rule 3 3 a ≤ 1) a)
  have A := hs (e 2) (by rw [multiplicity h]; decide)
  have B := hs (e 4) (by rw [multiplicity h]; decide)
  rw [(phases h r).2] at A
  rw [twist_four h r] at B
  obtain ⟨_,f,c⟩ := dimensions h r
  rw [← e.sum_comp,Fin.sum_univ_five] at trace
  simp only [multiplicity h, dim_four h r, f] at trace
  norm_num [rule, RankFive.table, RankFive.entries] at trace
  have eq : q ^ 2 = (d (e 3) - 1) * z (e 2) + z (e 4) := by
    apply mul_right_cancel₀ (ribbonSimpleDimensionOver_ne_zero ℂ r (e 3))
    linear_combination trace
  obtain ⟨a,b,m⟩ := signs (ribbonTwist_norm_one r _) (ribbonSimpleDimension_real r _)
    (phases h r).1 c A B eq
  rw [← a, ← b]
  exact ⟨hz _, hz _, m⟩

theorem primitive : IsPrimitiveRoot q 7 := (spectrum h r).2.2.2

theorem dim : d (e 3) = 1 + q + q⁻¹ := (spectrum h r).2.2.1

/-- The unnormalized crossing satisfies the Hecke relation with roots
`q²` and `-q³`. -/
theorem quadratic :
    (β_ X X).hom ≫ (β_ X X).hom =
      (q ^ 5) • 𝟙 (X ⊗ X) + (q ^ 2 - q ^ 3) • (β_ X X).hom := by
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := ℂ) _)
  intro j f
  change f ≫ _ = f ≫ _
  by_cases n : f = 0
  · rw [n,Limits.zero_comp,Limits.zero_comp]
  have nz := (primitive h r).ne_zero (by decide)
  have eig : ∃ v : ℂ, CrossingEigenvalue ℂ r (e 3) j (q * v) ∧
      v ^ 2 = q ^ 5 + (q ^ 2 - q ^ 3) * v := by
    obtain ⟨i,rfl⟩ := e.surjective j
    have m : 0 < fusionMultiplicity ℂ X X (e i).rep :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,n⟩
    rw [multiplicity h] at m
    rcases (by decide : ∀ i, 0 < rule 3 3 i → i = 2 ∨ i = 4) i m with rfl|rfl
    · refine ⟨q ^ 2,?_,by ring⟩
      rw [← pow_succ']
      exact (spectrum h r).1
    · refine ⟨-(q ^ 3),?_,by ring⟩
      rw [mul_neg,← pow_succ']
      exact (spectrum h r).2.1
  obtain ⟨v,a,b⟩ := eig
  have y := a f
  rw [Linear.comp_smul,mul_smul] at y
  have z := smul_right_injective _ nz y
  rw [← Category.assoc,z,Linear.smul_comp,z,smul_smul,← pow_two,b,
    Preadditive.comp_add,Linear.comp_smul,Linear.comp_smul,Category.comp_id,z,smul_smul,add_smul]

end CatLib.AdjointThreeFour
