/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:20:29 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurFourier

/-! # The precise normalization for Liu–Palcoux–Wu, Proposition 7.2

A nonzero Frobenius object with commutative endomorphisms gives a
Fourier pair at its own scale. It yields a canonical fusion bialgebra
with the original transform and functionals exactly when the algebra
unit is an isometry. Gauge normalization always gives a canonical pair
with multiplicative weights.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory Limits
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [CStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [UnitaryMonoidalCategory C] {A : C} [MonObj A]
  {I : Type*} [Fintype I] (E : Coordinates I A) (s : ScalarUnit C)
  (frob : IsBimoduleComultiplication (dagger μ[A])) (n : η[A] ≠ 0)

def Realizes (E : Coordinates I A) (s : ScalarUnit C)
    (frob : IsBimoduleComultiplication (dagger μ[A])) (P : FusionBialgebra I (Dual frob)) :=
  (∀ f, P.fourier f = fourier frob (E.eval f)) ∧
  (∀ f, P.integral f = haar s A (E.eval f)) ∧
  (∀ x, P.trace (fourier frob x) = dirac s A x)

def IsCanonical (s : ScalarUnit C) (frob : IsBimoduleComultiplication (dagger μ[A])) : Prop :=
  ∃ (r : ℕ) (F : Coordinates (Fin r) A) (P : FusionBialgebra (Fin r) (Dual frob)),
    Realizes F s frob P

theorem Coordinates.canonical_trace (x : A ⟶ A) :
    (E.pair s frob n).canonical.trace (fourier frob x) =
      (mass s A ^ 2)⁻¹ * dirac s A x := by
  let P := E.pair s frob n
  change (((P.scale ^ 2 * P.unitMass)⁻¹ : ℝ) : ℂ) * dirac s A x = _
  rw [E.pair_unit_mass,_root_.mul_one,Complex.ofReal_inv,Complex.ofReal_pow,E.pair_scale]

theorem Coordinates.realizes (e : η[A] ≫ dagger η[A] = 𝟙 (𝟙_ C)) :
    Realizes E s frob (E.pair s frob n).canonical := by
  have m : mass s A = 1 := by
    rw [mass,e,← scalar_id s 1,one_smul]
  refine ⟨fun f => ?_,E.canonical_integral s frob n,fun x => ?_⟩
  · rw [E.canonical_fourier,m,one_smul]
  rw [E.canonical_trace,m,one_pow,inv_one,_root_.one_mul]

theorem Realizes.isometry {E : Coordinates I A} {s : ScalarUnit C}
    {frob : IsBimoduleComultiplication (dagger μ[A])}
    {P : FusionBialgebra I (Dual frob)} (r : Realizes E s frob P) :
    η[A] ≫ dagger η[A] = 𝟙 (𝟙_ C) := by
  have a := P.fourier.apply_symm_apply 1
  rw [r.1,← fourier_unit,(fourier frob).injective.eq_iff,fourier_unit] at a
  have b := P.normalized
  rw [r.2.1,a,haar_unit] at b
  rw [← scalar_eq s (η[A] ≫ dagger η[A]),show scalar s _ = 1 from b,one_smul]

theorem canonical_iff [FiniteDimensional ℂ (A ⟶ A)] (h : Commuting A) :
    IsCanonical s frob ↔ η[A] ≫ dagger η[A] = 𝟙 (𝟙_ C) := by
  refine ⟨fun ⟨_,_,_,r⟩ => r.isometry,fun e => ?_⟩
  have a : η[A] ≠ 0 := fun z => id_unit s (by rw [← e,z,zero_comp])
  obtain ⟨r,⟨F⟩⟩ := exists_coordinates s frob h a
  exact ⟨r,F,_,F.realizes s frob a e⟩

include n in
theorem exists_pair [FiniteDimensional ℂ (A ⟶ A)] (h : Commuting A) :
    ∃ (r : ℕ) (F : Coordinates (Fin r) A) (P : FourierPair (Fin r) (Dual frob)),
      P.fourier = F.transform frob ∧ P.integral = (haar s A).comp F.eval.toLinearMap ∧
      P.trace = dualTrace s frob ∧ (P.scale : ℂ) = mass s A ∧ P.unitMass = 1 ∧
      P.canonical.weights.Multiplicative := by
  obtain ⟨r,⟨F⟩⟩ := exists_coordinates s frob h n
  exact ⟨r,F,F.pair s frob n,rfl,rfl,rfl,F.pair_scale s frob n,F.pair_unit_mass s frob n,
    F.canonical_multiplicative s frob n⟩

end CatLib.QuantumSchur
