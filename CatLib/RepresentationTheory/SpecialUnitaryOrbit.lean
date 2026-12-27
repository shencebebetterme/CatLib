/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:46:03 +08:00
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.Basic

/-! # Projective orbits of the special unitary group

Every nonzero complex vector can be moved onto any given line by an
element of the special unitary group. Consequently any quadratic minor
that vanishes along a dense projective orbit vanishes identically.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exists_unitary_multiple {x y : ι → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ M ∈ unitaryGroup ι ℂ, ∃ c : ℂ, c ≠ 0 ∧ M *ᵥ x = c • y := by
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra! h
    exact hx (Subsingleton.elim _ _)
  let E := EuclideanSpace ℂ ι
  have base (z : E) (hz : z ≠ 0) :
      ∃ b : OrthonormalBasis ι ℂ E, ∃ a : ℂ, a ≠ 0 ∧ b i = a • z := by
    let a : ℂ := (‖z‖ : ℂ)⁻¹
    have hn := norm_ne_zero_iff.mpr hz
    have hon : Orthonormal ℂ (({i} : Set ι).domRestrict (fun _ => a • z)) := by
      rw [orthonormal_subsingleton_iff]
      intro j
      change ‖a • z‖ = 1
      simp [norm_smul, a, abs_of_nonneg (norm_nonneg z), hn]
    obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
      (Module.finrank_eq_card_basis (EuclideanSpace.basisFun ι ℂ).toBasis)
    exact ⟨b, a, by simp [a, hn], hb i rfl⟩
  let u : E := WithLp.toLp 2 x
  let v : E := WithLp.toLp 2 y
  obtain ⟨b, a, ha, hb⟩ := base u (fun h => hx (congrArg WithLp.ofLp h))
  obtain ⟨d, t, ht, hd⟩ := base v (fun h => hy (congrArg WithLp.ofLp h))
  let L := b.equiv d (Equiv.refl ι)
  have hu : L u = (a⁻¹ * t) • v := by
    have e : L (b i) = d i := b.equiv_apply_basis d (Equiv.refl ι) i
    rw [hb, hd, map_smul] at e
    rw [mul_smul, ← e, inv_smul_smul₀ ha]
  let f := EuclideanSpace.basisFun ι ℂ
  refine ⟨_, L.toMatrix_mem_unitaryGroup f f, _, mul_ne_zero (inv_ne_zero ha) ht, ?_⟩
  have e := LinearMap.toMatrix_mulVec_repr f.toBasis f.toBasis L.toLinearEquiv.toLinearMap u
  rw [show L.toLinearEquiv.toLinearMap u = _ from hu] at e
  exact e

/-- A unitary matrix can be scaled into the special unitary group. -/
theorem exists_smul_specialUnitary [Nonempty ι] {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    ∃ z : ℂ, z ≠ 0 ∧ z • U ∈ specialUnitaryGroup ι ℂ := by
  have hn := Fintype.card_pos (α := ι)
  have hu := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)
  have hd : U.det ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq U.det⁻¹ hn
  have hz1 : ‖z‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne', ← norm_pow, hz, norm_inv, hu, inv_one]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz1 ▸ one_ne_zero)
  refine ⟨z, hz0, ?_⟩
  rw [mem_specialUnitaryGroup_iff, det_smul, hz, inv_mul_cancel₀ hd]
  refine ⟨?_, rfl⟩
  have hz' : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]
    simp
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm z, hz', one_smul, ← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff.mp hU

/-- The special unitary group acts transitively on the complex lines. -/
theorem exists_specialUnitary_multiple {x y : ι → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ M ∈ specialUnitaryGroup ι ℂ, ∃ c : ℂ, c ≠ 0 ∧ M *ᵥ x = c • y := by
  obtain ⟨U, hU, a, ha, h⟩ := exists_unitary_multiple hx hy
  have : Nonempty ι := by
    by_contra! h
    exact hx (Subsingleton.elim _ _)
  obtain ⟨z, hz, hzu⟩ := exists_smul_specialUnitary hU
  exact ⟨z • U, hzu, z * a, mul_ne_zero hz ha, by rw [smul_mulVec, h, mul_smul]⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*}

/-- A two-by-two minor vanishing on a nonzero orbit obstructs special
unitary density in *every* basis, even without a unitarity assumption. -/
theorem minor_eq_of_specialUnitary_subset_closure
    (b : Module.Basis ι ℂ V) (ρ : G → Module.End ℂ V)
    (h : ∀ U ∈ specialUnitaryGroup ι ℂ,
      U ∈ closure (Set.range fun g => LinearMap.toMatrix b b (ρ g)))
    (α β γ δ : V →ₗ[ℂ] ℂ) {x : V} (hx : x ≠ 0)
    (minor : ∀ g, α (ρ g x) * β (ρ g x) = γ (ρ g x) * δ (ρ g x)) (y : V) :
    α y * β y = γ y * δ y := by
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨U, hU, c, hc, hu⟩ := exists_specialUnitary_multiple
    (show b.equivFun x ≠ 0 by simpa using hx) (show b.equivFun y ≠ 0 by simpa using hy)
  let L (f : V →ₗ[ℂ] ℂ) := f.comp b.equivFun.symm.toLinearMap
  have cont (f : V →ₗ[ℂ] ℂ) :
      Continuous (fun M : Matrix ι ι ℂ => L f (M *ᵥ b.equivFun x)) :=
    (L f).continuous_of_finiteDimensional.comp
      (continuous_id.matrix_mulVec continuous_const)
  have sub : closure (Set.range fun g => LinearMap.toMatrix b b (ρ g)) ⊆
      {M | L α (M *ᵥ b.equivFun x) * L β (M *ᵥ b.equivFun x) =
        L γ (M *ᵥ b.equivFun x) * L δ (M *ᵥ b.equivFun x)} := by
    apply closure_minimal _ (isClosed_eq ((cont α).mul (cont β)) ((cont γ).mul (cont δ)))
    rintro _ ⟨g, rfl⟩
    have hg : LinearMap.toMatrix b b (ρ g) *ᵥ b.equivFun x = b.equivFun (ρ g x) :=
      LinearMap.toMatrix_mulVec_repr b b _ _
    simpa only [Set.mem_ofPred_eq, Pi.mul_apply, hg, L, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using minor g
  have eq := sub (h U hU)
  simp only [Set.mem_ofPred_eq, hu, L, LinearMap.comp_apply, LinearEquiv.coe_coe,
    map_smul, LinearEquiv.symm_apply_apply, smul_eq_mul] at eq
  apply mul_left_cancel₀ (mul_ne_zero hc hc)
  convert eq using 1 <;> ring

end CatLib
