/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:53:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeTest
public import CatLib.FusionCategory.Frobenius.StageField
public import CatLib.NumberTheory.TotalPositivityQuotient

/-! # Detecting stage automorphisms by the Galois vacuum dimension -/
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


theorem intrinsic_mem_stage (n : ℕ) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) :
    D s ∈ K n := by
  rw [index_weight s (e₀) n]
  exact (K n).mul_mem (IntermediateField.natCast_mem _ _) (mass_mem _ _)

theorem GlobalConjugacy.primitive (conj : GlobalConjugacy C)
    (p : PivotalStructure C) (hs : p.IsSpherical) (n : ℕ)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) : ℚ⟮D s⟯ = K (n+1) := by
  let : FiniteDimensional ℚ (K (n+1)) := finite_stage C _
  have mem := intrinsic_mem_stage (n+1) s
  apply IntermediateField.eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr mem)
  obtain ⟨τ,eq⟩ := conj
  have alg : IsIntegral ℚ (D s) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) (⟨_,mem⟩ : K (n+1))).map (K (n+1)).val
  rw [field_eq_global p hs n,← global_dimension τ eq s,
    adjoin.finrank alg,adjoin.finrank (show IsIntegral ℚ (τ (D s)) from alg.map τ.toAlgHom),minpoly.algEquiv_eq]

theorem fixed_quotient {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {z : ℂ} (mem : z ∈ E) (pos : IsTotallyPositiveAlgebraic z) (σ : A)
    (other : IsTotallyPositiveAlgebraic (σ z)) (fixed : σ (z / σ z) = z / σ z) :
    σ z = z := by
  let t := z / σ z
  have eq (i : ℕ) : t ^ i = z / (σ ^ i) z := by
    induction i with
    | zero => simpa using (div_self pos.ne_zero).symm
    | succ i ih =>
      have e := congrArg σ ih
      rw [map_pow,show σ t = t from fixed,map_div₀] at e
      rw [pow_succ',e,pow_succ']
      exact div_mul_div_cancel₀ other.ne_zero
  have sub : Set.range (fun i : ℕ => t ^ (i+1)) ⊆
      Set.range (fun j : E →ₐ[ℚ] ℂ => z / j ⟨z,mem⟩) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(σ ^ (i+1)).toAlgHom.comp E.val,(eq (i+1)).symm⟩
  have one : t = 1 := (pos.div other).eq_one_of_finite ((Set.finite_range _).subset sub)
    ⟨0,pow_one _⟩ (by rintro _ ⟨i,rfl⟩; exact ⟨i+1,pow_succ _ _⟩)
  exact ((div_eq_one_iff_eq other.ne_zero).mp one).symm

theorem GlobalConjugacy.vacuum_moves (conj : GlobalConjugacy C)
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (σ : A) (mv : ¬ K (n+1) ≤ fixedBy σ) :
    σ (D s / σ (D s)) ≠ D s / σ (D s) := by
  let : FiniteDimensional ℚ (K (n+1)) := finite_stage C _
  intro fix
  have pos : IsTotallyPositiveAlgebraic (σ (D s)) := by
    rw [intrinsic_eq_spherical s p hs]
    exact (dualCodegree_conjugate_pivotal p hs σ.toRingEquiv) ▸
      dualCodegree_totallyPositive (σ.toRingEquiv.toRingHom.comp (pivotalCharacter p))
  apply mv
  rw [← conj.primitive p hs n s]
  exact adjoin_simple_le_iff.mpr (fixed_quotient (intrinsic_mem_stage (n+1) s)
    (categoricalDimOfIso_totallyPositive ℂ s) σ pos fix)

end CatLib.Frobenius.Tower.OrbitDegree
