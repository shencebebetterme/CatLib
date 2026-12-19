/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:18:17 +08:00
-/
module

public import CatLib.FusionRing.Grading.SpectrumInclusion
public import CatLib.FusionRing.Grading.ImprimitivityIndex

/-! # The peripheral characters of a generator -/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped Classical
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
set_option backward.isDefEq.respectTransparency false
/-- Burciu's character center, with no commutativity needed. -/
def characterCenter (x : A) := {χ : A →+* ℂ // ‖χ x‖ = B.fpDim x}

variable (hu : B.IsUnital) {x : A} (hx : ∀ i, 0 ≤ B.basis.repr x i)
  (gen : B.PowerGenerates x) {z : ℂ} (hz : ‖z‖ = 1)
local notation "μ" => z * (B.fpDim x : ℂ)

include hu hx gen hz in
theorem peripheral_ext {v w : A →ₗ[ℤ] ℂ} (one : v 1 = w 1)
    (ev : ∀ a, v (x*a) = (μ)*v a) (ew : ∀ a, w (x*a) = (μ)*w a) : v = w := by
  by_contra ne
  exact (B.eigenfunctional_on_power hu hx gen hz (v-w) (sub_ne_zero.mpr ne)
    (fun y => by simp only [LinearMap.sub_apply,ev,ew,mul_sub])).1 (by simp [one])

include hu hx gen hz in
/-- All translates of a normalized eigenfunctional are scalar multiples.
Hence it is multiplicative, and any character with this value agrees with it. -/
theorem peripheral_character (h : (μ) ∈ B.leftSpectrum x) :
    ∃! χ : A →+* ℂ, χ x = (μ) := by
  obtain ⟨w,nw,e⟩ := B.toPositiveBasis.normalized_eigenfunctional h
  let v := (w 1)⁻¹ • w
  have one : v 1 = 1 := inv_mul_cancel₀ nw
  have ev (a) : v (x*a) = (μ)*v a := by
    change (w 1)⁻¹ * w (x*a) = _ * ((w 1)⁻¹ * w a)
    rw [e]; ring
  have mul (a b) : v (a*b) = v a * v b := by
    have t : v.comp (LinearMap.mulRight ℤ b) = v b • v := by
      refine B.peripheral_ext hu hx gen hz ?_ ?_ ?_
      · change v (1*b) = v b * v 1
        rw [one,one_mul,mul_one]
      · intro c
        change v (x*c*b) = _ * v (c*b)
        rw [mul_assoc,ev]
      intro c
      change v b * v (x*c) = _ * (v b * v c)
      rw [ev]; ring
    exact (LinearMap.congr_fun t a).trans (mul_comm (v b) (v a))
  let χ : A →+* ℂ := { v.toAddMonoidHom with map_one' := one, map_mul' := mul }
  refine ⟨χ,show v x = _ by simpa only [mul_one,one] using ev 1,?_⟩
  intro ψ hp
  have same : ψ.toIntLinearMap = v := by
    refine B.peripheral_ext hu hx gen hz ((map_one ψ).trans one.symm) ?_ ev
    intro a
    change ψ (x*a) = _ * ψ a
    rw [map_mul,hp]
  exact RingHom.ext fun a => LinearMap.congr_fun same a
variable (a : I) (ha : B.PowerGenerates (B.basis a))
local notation "D" => B.fpDim (B.basis a)
local notation "p" => B.imprimitivityIndex (B.basis a)

include hu ha in
/-- Burciu, Corollary 4.7. There is one character at each peripheral
phase, parameterized by the p-th roots of unity. -/
theorem center_equiv_exists :
    ∃ e : rootsOfUnity (p) ℂ ≃ B.characterCenter (B.basis a),
      ∀ ξ, (e ξ).val (B.basis a) = (ξ.val:ℂ) * (D:ℂ) := by
  let := NeZero.mk (show (p) ≠ 0 by
    rw [B.imprimitivityIndex_eq_orderOf hu a ha]
    let : Finite B.UniversalGradingGroup :=
      Finite.of_surjective _ (B.universalGrading_faithful hu)
    exact (orderOf_pos _).ne')
  have pos := B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) a
  have nd := Complex.ofReal_ne_zero.mpr pos.ne'
  have unique (ξ : rootsOfUnity (p) ℂ) :
      ∃! χ : A →+* ℂ, χ (B.basis a) = (ξ.val:ℂ) * (D:ℂ) := by
    have norm := Complex.norm_eq_one_of_mem_rootsOfUnity ξ.property
    refine B.peripheral_character hu (B.basis_coords_nonneg a) ha norm ?_
    rw [B.peripheral_iff_pow_eq_one hu a ha _ norm,← B.imprimitivityIndex_eq_orderOf hu a ha]
    exact (mem_rootsOfUnity _ _).mp ξ.property
  choose χ val only using fun (ξ : rootsOfUnity (p) ℂ) => show ∃ ψ : A →+* ℂ, ψ (B.basis a) = (ξ.val:ℂ) * (D:ℂ) ∧
      ∀ ψ' : A →+* ℂ, ψ' (B.basis a) = (ξ.val:ℂ) * (D:ℂ) → ψ' = ψ from unique ξ
  let f : rootsOfUnity (p) ℂ → B.characterCenter (B.basis a) := fun ξ =>
    ⟨χ ξ,by rw [val,norm_mul,Complex.norm_eq_one_of_mem_rootsOfUnity ξ.property,
      one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]⟩
  have inj : Function.Injective f := by
    intro ξ η h
    have eq : χ ξ (B.basis a) = χ η (B.basis a) :=
      DFunLike.congr_fun (congrArg Subtype.val h) _
    rw [val,val] at eq
    exact Subtype.ext (Units.ext (mul_right_cancel₀ nd eq))
  have sur : Function.Surjective f := by
    rintro ⟨ψ,norm⟩
    have nz : ‖ψ (B.basis a) / (D:ℂ)‖ = 1 := by
      rw [norm_div,norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,div_self pos.ne']
    let u := Units.mk0 (ψ (B.basis a) / (D:ℂ)) (norm_pos_iff.mp (nz.symm ▸ zero_lt_one))
    have eq : ψ (B.basis a) = (u:ℂ) * (D:ℂ) := (div_mul_cancel₀ _ nd).symm
    have mem : u ∈ rootsOfUnity (p) ℂ := by
      rw [mem_rootsOfUnity,B.imprimitivityIndex_eq_orderOf hu a ha,
        ← B.peripheral_iff_pow_eq_one hu a ha u nz,← eq,B.mem_leftSpectrum_iff]
      refine ⟨ψ.toIntLinearMap,fun h => (one_ne_zero : (1:ℂ) ≠ 0) ?_,fun y => map_mul ψ _ y⟩
      exact (map_one ψ).symm.trans (LinearMap.congr_fun h 1)
    exact ⟨⟨u,mem⟩,Subtype.ext (only _ ψ eq).symm⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,val⟩
end CatLib.BasedRingData
