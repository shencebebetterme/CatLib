/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:28:36 +08:00
-/
module

public import CatLib.FusionRing.NearIntegral.Extension
public import CatLib.FusionRing.Codegree.Extension

/-! # All irreducible complex actions of a near-integral fusion ring -/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData.IsNearIntegralAt
open Finset Module
open scoped Classical
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A scalar action factors uniquely through a character. -/
theorem scalar_character {R : Type*} [Ring R] (g : R →+* End ℂ V) (irr : Irreducible g)
    (sc : ∀ x, ∃ z : ℂ, g x = z • 1) :
    finrank ℂ V = 1 ∧ ∃ χ : R →+* ℂ, ∀ x, g x = χ x • 1 := by
  let := irr.1
  choose c hc using sc
  have inj := smul_left_injective ℂ (one_ne_zero : (1 : End ℂ V) ≠ 0)
  constructor
  · obtain ⟨v,hv⟩ := exists_ne (0:V)
    apply (finrank_eq_one_iff_of_nonzero v hv).mpr
    apply (irr.2 _ ?_).resolve_left (by simpa using hv)
    intro a w hw
    rw [hc]
    exact Submodule.smul_mem _ _ hw
  · refine ⟨{ toFun := c, map_zero' := ?_, map_one' := ?_, map_add' := ?_,
              map_mul' := ?_ },hc⟩
    · apply inj; dsimp only; rw [← hc,map_one,one_smul]
    · intro x y; apply inj; dsimp only
      rw [← hc,map_mul,hc x,hc y,smul_mul_assoc,one_mul,smul_smul]
    · apply inj; dsimp only; rw [← hc,map_zero,zero_smul]
    · intro x y; apply inj; dsimp only; rw [add_smul,← hc,← hc,← hc,map_add]


variable {I A : Type*} [Fintype I] [Ring A] {B : BasedRingData I A} {ρ : I}
    (h : B.IsNearIntegralAt ρ) (hu : B.IsUnital)
local notation "b" => B.basis

variable (g : A →+* End ℂ V)
local notation "fp" => B.fpDimRingHom hu (B.isTransitive_of_unital hu)

include h hu in
theorem exceptional_central (x : A) : b ρ * x = x * b ρ := by
  rw [← (b).sum_repr x,mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_smul_comm,smul_mul_assoc]
  by_cases hi : i = ρ
  · rw [hi]
  have c : B.coeff i ρ ρ = B.coeff ρ i ρ := by
    exact_mod_cast (h.integral_left hu hi).trans (h.integral_right hu hi).symm
  rw [h.mul_exceptional hi,h.exceptional_mul hi,c]

include h hu in
theorem exceptional_scalar [FiniteDimensional ℂ V] (irr : Irreducible g) :
    ∃ z : ℂ, g (b ρ) = z • 1 := by
  let := irr.1
  obtain ⟨z,e⟩ := (g (b ρ)).exists_eigenvalue
  have full : (g (b ρ)).eigenspace z = ⊤ := by
    refine (irr.2 _ ?_).resolve_left e
    intro a v hv
    rw [End.mem_eigenspace_iff,← End.mul_apply,← map_mul,h.exceptional_central hu,
      map_mul,End.mul_apply,End.mem_eigenspace_iff.mp hv,map_smul]
  exact ⟨z,LinearMap.ext fun v =>
    End.mem_eigenspace_iff.mp (full.ge (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V)))⟩

include h hu in
theorem nonzero_classification [FiniteDimensional ℂ V] (irr : Irreducible g) (nz : g (b ρ) ≠ 0) :
    finrank ℂ V = 1 ∧ ∃ χ : A →+* ℂ,
      (χ = Complex.ofRealHom.comp (fp) ∨ χ = h.negativeCharacter hu) ∧ ∀ x, g x = χ x • 1 := by
  obtain ⟨z,e⟩ := h.exceptional_scalar hu g irr
  have z0 : z ≠ 0 := fun t => nz (by rw [e,t,zero_smul])
  have sc (i : I) : ∃ c : ℂ, g (b i) = c • 1 := by
    by_cases hi : i = ρ
    · exact ⟨z,hi.symm ▸ e⟩
    refine ⟨B.coeff i ρ ρ,?_⟩
    apply smul_right_injective _ z0
    dsimp only
    rw [smul_comm,Int.cast_smul_eq_zsmul,← e,← map_zsmul,← h.mul_exceptional hi,map_mul,
      e,mul_smul_comm,mul_one]
  choose c hc using sc
  have all (x : A) : ∃ z : ℂ, g x = z • 1 := by
    refine ⟨∑ i, ((b).repr x i : ℂ) * c i,?_⟩
    conv_lhs => rw [← (b).sum_repr x]
    simp only [map_sum,map_zsmul,hc,sum_smul,mul_smul,Int.cast_smul_eq_zsmul]
  obtain ⟨d,χ,w⟩ := scalar_character g irr all
  refine ⟨d,χ,(h.character_ne_zero_iff hu χ).mp ?_,w⟩
  exact fun zero => nz (by rw [w,zero,zero_smul])

theorem restrict_irreducible (irr : Irreducible g) (z : g (b ρ) = 0) :
    Irreducible (g.comp (h.complement hu).subtype) := by
  refine ⟨irr.1,fun U inv => irr.2 U ?_⟩
  intro x v hv
  have w : g (h.project hu x) v ∈ U := inv (h.project hu x) v hv
  rwa [coe_project,map_sub,map_zsmul,z,smul_zero,sub_zero] at w


/-- The Perron character cannot occur among the restrictions of the
representations killing ρ. Its value on the regular part would be N. -/
theorem restrict_nonPerron [Nontrivial V] (z : g (b ρ) = 0) :
    h.NonPerron hu (g.comp (h.complement hu).subtype) := by
  by_contra bad
  unfold NonPerron at bad
  push Not at bad
  have zero := congrArg g (B.sum_coeff_smul ρ ρ)
  rw [map_mul,z,mul_zero,map_sum,← sum_erase_add _ _ (mem_univ ρ),map_zsmul,z,smul_zero,add_zero] at zero
  have value : (∑ i ∈ univ.erase ρ, g (B.coeff ρ ρ i • b i)) =
      (B.nearMass ρ : ℂ) • (1 : End ℂ V) := by
    rw [nearMass,Complex.ofReal_sum,sum_smul]
    refine sum_congr rfl fun i hi => ?_
    have ne := (mem_erase.mp hi).1
    have u := bad i ne
    change g (h.project hu (b i)) = _ at u
    rw [h.project_basis hu ne] at u
    have e : (B.coeff ρ ρ i : ℝ) = B.fpDim (b i) := h.square_coeff hu ne
    rw [map_zsmul,u,← e,Complex.ofReal_pow,Complex.ofReal_intCast,sq,mul_smul,
      Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (h.mass_pos hu).ne') one_ne_zero (value.symm.trans zero)

end CatLib.BasedRingData.IsNearIntegralAt
