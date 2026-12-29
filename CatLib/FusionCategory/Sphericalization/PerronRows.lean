/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:18:17 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BraidedSquares
public import CatLib.FusionCategory.Codegree.DistinguishedRows

/-!
# Ordinary rows indexed by simple objects

If the vacuum orbit covers all but at most one simple, the reciprocal
ordinary weights give a complete list of formal codegrees. They determine
the characters and their Galois action. This uses no spherical structure
on the original braided category.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center Frobenius.coverBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "D" => Cover C
local notation "I" => SimpleClass C
open GrothendieckRing InducedUnit FusionCenter.Restriction CharacterProjector
open scoped ComplexConjugate
local notation "P" => coverPivotal C
local notation "F" => fusionGlobalFPDim (C := C) ℂ

open IntermediateField
open scoped IntermediateField
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "K" => dimensionField C
local notation "o" => (fusionUnitClass (C := C) ℂ)
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois

local notation "R" => (GrothendieckRing C →+* ℂ)

variable (C) in
/-- A complete character table indexed by distinct reciprocal Perron weights. -/
structure PerronRows where
  χ : I ≃ R
  codegree : ∀ i, dualCodegree (χ i) = (perronMass C i : ℂ)⁻¹
  injective : Function.Injective (perronMass C)

namespace PerronRows

theorem of_almost_transitive (inj : Function.Injective (perronMass C))
    (s : Finset (SimpleClass C)) (rem : (sᶜ : Finset I).card ≤ 1)
    (orbit : ∀ i ∈ s, ∃ σ : G, σ (perronMass C o : ℂ) = (perronMass C i : ℂ)) :
    Nonempty (PerronRows C) := by
  have sum : ∑ i, (perronMass C i : ℂ) = 1 := by
    rw [← Complex.ofReal_sum,perronMass_sum,Complex.ofReal_one]
  have dist : Function.Injective (fun i => (perronMass C i : ℂ)) :=
    Complex.ofReal_injective.comp inj

  have occ (i : I) (hi : i ∈ s) : ∃ χ : R, dualCodegree χ = (perronMass C i : ℂ)⁻¹ := by
    obtain ⟨σ,h⟩ := orbit i hi
    refine ⟨σ.toRingEquiv.toRingHom.comp
      (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)), ?_⟩
    rw [dualCodegree_comp,Frobenius.Tower.OrbitDegree.fp_codegree,← h,
      perronMass_vacuum,Complex.ofReal_inv,map_inv₀,inv_inv]
    rfl
  obtain ⟨χ,h⟩ := Codegree.rows_of_distinct_weights _ dist sum s rem occ
  exact ⟨χ,h,inj⟩

variable (T : PerronRows C)

/-- Ordinary character value. -/
def row (i j : I) := T.χ i (of j.rep)

theorem row_unit (i : I) : T.row i o = 1 := by
  rw [row,of_iso (fusionUnitClassRepIso ℂ),of_unit,map_one]

theorem row_integral (i j : I) : IsIntegral ℤ (T.row i j) :=
  grothendieck_character_isIntegral _ _

include T in
theorem degree_injective : Function.Injective (dualCodegree (C := C) (k := ℂ)) := by
  intro χ ψ eq
  obtain ⟨i,rfl⟩ := T.χ.surjective χ
  obtain ⟨j,rfl⟩ := T.χ.surjective ψ
  rw [T.codegree,T.codegree,inv_inj,Complex.ofReal_inj] at eq
  exact congrArg T.χ (T.injective eq)


theorem row_vacuum (i : I) : T.row o i = (fusionFPDim ℂ i.rep : ℂ) := by
  have eq : T.χ o = Complex.ofRealHom.comp (fusionFPCharacter ℂ) := by
    apply T.degree_injective
    rw [T.codegree,perronMass_vacuum,Complex.ofReal_inv,inv_inv,
      Frobenius.Tower.OrbitDegree.fp_codegree]
  simp [row,eq]

theorem row_mul (a i j : I) :
    T.row a i * T.row a j =
      ∑ t, (fusionMultiplicity ℂ i.rep j.rep t.rep : ℂ) * T.row a t := by
  rw [row,row,← map_mul,← of_tensor,of_eq_sum_simples ℂ]
  simp [fusionMultiplicity,zsmul_eq_mul,row]

include T in
theorem separated : SeparatedMasses C :=
  fun _ _ eq _ => T.injective eq

theorem row_real (i j : I) : conj (T.row i j) = T.row i j := by
  rw [row,← character_dual_eq_conjugate,← of_iso (fusionDualClassRepIso ℂ j),
    dual_of_separated T.separated]


theorem row_pair (i j : I) :
    ∑ t, T.row i t * T.row j t = if i = j then (perronMass C i : ℂ)⁻¹ else 0 := by
  have h := Codegree.cross_character (T.χ i) (T.χ j)
  simp only [T.codegree,T.χ.injective.eq_iff] at h
  rw [← h]
  exact Finset.sum_congr rfl fun t _ => congrArg (T.row i t * ·) (T.row_real j t).symm

theorem row_square (i : I) : ∑ t, T.row i t ^ 2 = (perronMass C i : ℂ)⁻¹ := by
  simpa [sq] using T.row_pair i i

theorem row_orth {i j : I} (ne : i ≠ j) : ∑ t, T.row i t * T.row j t = 0 := by
  rw [T.row_pair,ite_eq_right ne]

theorem row_triple (a b c : I) :
    ∃ n : ℕ, ∑ i, (perronMass C i : ℂ) * T.row i a * T.row i b * T.row i c = n := by
  have h := Codegree.full_unit_object T.χ T.χ.injective ((a.rep ⊗ b.rep) ⊗ c.rep)
  refine ⟨_,Eq.trans ?_ h⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [of_tensor,of_tensor,map_mul,map_mul,T.codegree,div_inv_eq_mul]
  unfold row
  ring


variable (nd : IsMugerNondegenerate C) [Fintype (SimpleClass (Cover C))]

theorem row_action (σ : G) (i j : I) :
    σ (T.row i j) = T.row (signedPerm nd σ i) j := by
  have h : σ.toRingEquiv.toRingHom.comp (T.χ i) = T.χ (signedPerm nd σ i) := by
    apply T.degree_injective
    rw [dualCodegree_comp,T.codegree,T.codegree]
    exact (map_inv₀ σ _).trans (congrArg Inv.inv (perronMass_action nd σ i))
  exact DFunLike.congr_fun h _

include nd in
theorem row_mem (i j : I) : T.row i j ∈ K := by
  refine mem_of_stabilizer (K) (T.row_integral i j).tower_top ?_
  intro σ fixed
  have same := T.injective (Complex.ofReal_injective
    ((perronMass_action nd σ i).symm.trans (fixed _ (perronMass_mem nd i))))
  rw [T.row_action nd,same]

end PerronRows
end CatLib.IntrinsicSphericalization
