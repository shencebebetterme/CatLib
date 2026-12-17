/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:24:54 +08:00
-/
module

public import CatLib.FusionCategory.Center.RibbonGenerators
public import CatLib.Modular.CongruenceCoordinates
public import CatLib.Modular.GroupPresentation
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Unitary operators of a complex spherical Drinfeld center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix CongruenceProjection
open scoped ComplexConjugate Classical MatrixGroups
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I]
local notation "V" => EuclideanSpace ℂ I

/-- The coordinate action of a unitary matrix on finite Euclidean space. -/
def unitaryCoordinateAction : unitary (Matrix I I ℂ) →* (V ≃ₗᵢ[ℂ] V) := by
  let f := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
  let h : Matrix I I ℂ →⋆* (V →L[ℂ] V) := {f.toMonoidHom with map_star' := map_star f}
  exact Unitary.linearIsometryEquiv.toMonoidHom.comp (Unitary.map h).toMonoidHom

theorem unitaryCoordinateAction_apply (A : unitary (Matrix I I ℂ)) (v : V) (i : I) :
    unitaryCoordinateAction A v i = ((A : Matrix I I ℂ) *ᵥ WithLp.ofLp v) i := rfl

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
local notation "t" => twistScalar ℂ r
local notation "H" => EuclideanSpace ℂ L
include hs ht

/-- The inversion and translation act by the normalized categorical S matrix
and the inverse twist, and obey the two defining modular group relations. -/
theorem exists_center_modular_generators :
    ∃ s u : H ≃ₗᵢ[ℂ] H, s^4 = 1 ∧ (s*u)^3 = s^2 ∧
      (∀ i j : L, s (basisVector i) j = r.sMatrix ℂ i j / D) ∧
      ∀ (w : H) (i : L), u w i = (t i)⁻¹ * w i := by
  let S : unitary (Matrix L L ℂ) := ⟨centerNormalizedS p r,
    Matrix.mem_unitaryGroup_iff'.mpr (centerNormalizedS_unitary p hs r ht)⟩
  let T : unitary (Matrix L L ℂ) := ⟨diagonal (fun i : L => (t i)⁻¹), by
    apply Matrix.diagonal_mem_unitary.mpr
    apply Pi.mem_unitary_iff.mpr
    intro i
    have nz : t i ≠ 0 := fun z => by have eq := ribbonTwist_norm_one r i; simp [z] at eq
    simp [Unitary.mem_iff,← Complex.inv_eq_conj (ribbonTwist_norm_one r i),nz]⟩
  have four : S^4 = 1 := Subtype.ext (centerNormalizedS_pow_four p hs r ht)
  have cube : (S*T)^3 = S^2 := Subtype.ext (centerNormalizedS_mul_inverseTwist_cube p hs r ht)
  refine ⟨unitaryCoordinateAction S,unitaryCoordinateAction T,?_,?_,?_,?_⟩
  · rw [← map_pow,four,map_one]
  · rw [← map_mul,← map_pow,cube,map_pow]
  · intro i j
    rw [unitaryCoordinateAction_apply]
    change ((centerNormalizedS p r) *ᵥ Pi.single i 1) j = _
    rw [Matrix.mulVec_single_one]
    exact congrArg (· / D) (sMatrix_swap r j i)
  · intro w i
    rw [unitaryCoordinateAction_apply]
    change ((diagonal (fun i : L => (t i)⁻¹)) *ᵥ WithLp.ofLp w) i = _
    rw [Matrix.mulVec_diagonal]

/-- The canonical integral modular representation, with its categorical
inversion and translation coefficients in the simple basis. -/
theorem exists_center_modular_representation :
    ∃ ρ : SL(2,ℤ) →* (H ≃ₗᵢ[ℂ] H),
      (∀ i j : L, ρ ModularGroup.S (basisVector i) j = r.sMatrix ℂ i j / D) ∧
      ∀ (w : H) (i : L), ρ ModularGroup.T w i = (t i)⁻¹ * w i := by
  obtain ⟨s,u,four,cube,hs',hu⟩ := exists_center_modular_generators p hs r ht
  obtain ⟨ρ,rs,rt⟩ := ModularGroupPresentation.exists_hom s u four cube
  exact ⟨ρ,rs ▸ hs',rt ▸ hu⟩

end CatLib.FusionCenter
