/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:19:07 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurCoordinates
public import CatLib.FusionRing.Analysis.NormalizedPair
public import CatLib.FusionRing.Analysis.DualJones

/-! # The Fourier pair of a multiplicity-free dagger Frobenius algebra

Liu–Palcoux–Wu, §7. The identity on morphisms gives the Fourier
transform. The original Haar and Dirac functionals satisfy Plancherel
and the Jones atom has mass one at every scale.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [CStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [UnitaryMonoidalCategory C] {A : C} [MonObj A]
  {I : Type*} (E : Coordinates I A) (s : ScalarUnit C)
  (frob : IsBimoduleComultiplication (dagger μ[A])) (n : η[A] ≠ 0)

namespace Coordinates
include frob n in
theorem integral_positive : IsPositiveTrace ((haar s A).comp E.eval.toLinearMap) := by
  refine ⟨fun f g => by rw [mul_comm],?_,?_⟩
  · intro f
    change haar s A (E.eval (star f)) = star (haar s A (E.eval f))
    rw [E.map_star,haar_dagger]
  intro f nf
  have p := haar_positive s frob (connected_of_commuting s E.commuting n) n ((map_ne_zero_iff _ E.eval.injective).mpr nf)
  obtain ⟨r,q⟩ := Complex.pos_iff.mp p
  refine ⟨_,r,?_⟩
  change haar s A (E.eval (f * star f)) = _
  rw [E.mul,E.map_star,E.commuting]
  exact Complex.ext rfl q.symm

def transform : (I → ℂ) ≃ₗ[ℂ] Dual frob := E.eval.trans (fourier frob)

theorem inverse_product (f g : I → ℂ) :
    (E.transform frob).symm (E.transform frob f * E.transform frob g) =
      E.eval.symm (convolution (E.eval f) (E.eval g)) := rfl

theorem inverse_star (f : I → ℂ) :
    (E.transform frob).symm (star (E.transform frob f)) =
      E.eval.symm (reflect frob (E.eval f)) := rfl

theorem schur (f g : I → ℂ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ (E.transform frob).symm (E.transform frob f * E.transform frob g) := by
  rw [E.inverse_product,← E.positive_iff,LinearEquiv.apply_symm_apply]
  exact positive ((E.positive_iff _).mpr hf) ((E.positive_iff _).mpr hg)

theorem modular (f g : I → ℂ) :
    (E.transform frob).symm (star (E.transform frob (f*g))) =
    (E.transform frob).symm (star (E.transform frob f)) *
      (E.transform frob).symm (star (E.transform frob g)) := by
  apply E.eval.injective
  rw [E.inverse_star,E.inverse_star,E.inverse_star,E.mul,E.mul,reflect_comp,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

variable [Fintype I]

def pair (n : η[A] ≠ 0) : FourierPair I (Dual frob) where
  fourier := E.transform frob
  integral := (haar s A).comp E.eval.toLinearMap
  trace := dualTrace s frob
  integral_positive := E.integral_positive s frob n
  trace_positive := dualTrace_positive s frob E.commuting n
  plancherel f g := by
    change dirac s A (convolution (reflect frob (E.eval f)) (E.eval g)) = haar s A (E.eval _)
    rw [plancherel s frob (connected_of_commuting s E.commuting n) n,E.mul,E.map_star]
  schur := E.schur frob
  modular := E.modular frob
  unit := (E.exists_jones s n).choose
  scale := (mass s A).re
  scale_pos := (Complex.pos_iff.mp (mass_pos s n)).1
  jones := by
    rw [show ((mass s A).re : ℂ) = mass s A from
      Complex.ext rfl (Complex.pos_iff.mp (mass_pos s n)).2]
    exact (E.exists_jones s n).choose_spec

theorem pair_scale : ((E.pair s frob n).scale : ℂ) = mass s A :=
  Complex.ext rfl (Complex.pos_iff.mp (mass_pos s n)).2

theorem pair_unit_mass : (E.pair s frob n).unitMass = 1 := by
  let P := E.pair s frob n
  have e : P.integral (P.fourier.symm 1) = mass s A := by
    change haar s A (E.eval (E.eval.symm (convolutionUnit A))) = _
    rw [LinearEquiv.apply_symm_apply,haar_unit]
  rw [P.jones,map_smul,smul_eq_mul,E.pair_scale] at e
  have m := mul_left_cancel₀ (mass_pos s n).ne' (e.trans (mul_one (mass s A)).symm)
  change (P.integral _).re = 1
  rw [m,Complex.one_re]

theorem canonical_fourier (f : I → ℂ) :
    (E.pair s frob n).canonical.fourier f = mass s A • fourier frob (E.eval f) := by
  change (E.pair s frob n).normalize.fourier _ = _
  rw [FourierPair.normalize_fourier,E.pair_scale]
  rfl

theorem canonical_integral (f : I → ℂ) :
    (E.pair s frob n).canonical.integral f = haar s A (E.eval f) := by
  change (((E.pair s frob n).unitMass⁻¹ : ℝ) : ℂ) * haar s A (E.eval f) = _
  rw [E.pair_unit_mass,inv_one,Complex.ofReal_one,_root_.one_mul]

theorem canonical_multiplicative : (E.pair s frob n).canonical.weights.Multiplicative := by
  apply (E.pair s frob n).canonical.multiplicative_iff_square.mpr
  refine ⟨haar s A (𝟙 A),?_⟩
  rw [E.canonical_fourier,E.one,smul_mul_assoc,mul_smul_comm,← fourier_mul,
    convolution_id s frob (connected_of_commuting s E.commuting n) n,map_smul,← mul_smul,← mul_smul,← mul_smul]
  congr 1
  have := (mass_pos s n).ne'
  field_simp

end Coordinates
end CatLib.QuantumSchur
