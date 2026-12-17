/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:53:40 +08:00
-/
module

public import CatLib.FusionRing.Grading.PeripheralSpectrum
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The imprimitivity index of a generating basis element

The peripheral spectrum consists exactly of the dimension multiplied
by the roots of unity of order dividing the order of the universal
degree. See Burciu, arXiv:1503.04601, Theorems 4.1 and 4.2.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace CatLib.BasedRingData
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
    (hu : B.IsUnital) (a : I) (gen : B.PowerGenerates (B.basis a))
local notation "γ" => B.universalGrading
local notation "p" => orderOf (B.universalGrading.degree a)
local notation "D" => B.fpDim (B.basis a)

include hu in
theorem degree_of_power {G : Type*} [Group G] (δ : B.toPositiveBasis.Grading G)
    (i : I) (n : ℕ) (hi : B.basis.repr (B.basis a ^ n) i ≠ 0) :
    δ.degree i = δ.degree a ^ n := by
  induction n generalizing i with
  | zero =>
    obtain ⟨u, e⟩ := hu
    rw [pow_zero, ← e, Module.Basis.repr_self, Finsupp.single_apply] at hi
    have eq : u = i := by by_contra h; simp [h] at hi
    subst i
    have c : B.coeff u u u ≠ 0 := by
      unfold PositiveBasis.coeff
      rw [e, one_mul, ← e]; simp
    simpa using (mul_left_cancel (show δ.degree u * δ.degree u = δ.degree u * 1 by
      rw [← δ.mul_degree u u u c, mul_one]))
  | succ n ih =>
    rw [pow_succ] at hi
    change B.basis.coord i _ ≠ 0 at hi
    rw [← B.basis.sum_repr (B.basis a ^ n), Finset.sum_mul, map_sum] at hi
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    rw [smul_mul_assoc, map_smul, smul_eq_mul] at hj
    rw [δ.mul_degree j a i (right_ne_zero_of_mul hj), ih j (left_ne_zero_of_mul hj), pow_succ]

include hu in
/-- A grading by complex units twists the dimension character to give
an eigenfunctional for left multiplication. -/
theorem graded_eigenvalue (δ : B.toPositiveBasis.Grading ℂˣ) :
    (δ.degree a : ℂ) * (D : ℂ) ∈ B.leftSpectrum (B.basis a) := by
  let d := Complex.ofRealHom.comp (B.fpDimRingHom hu (B.isTransitive_of_unital hu))
  let v := B.basis.constr ℤ (fun i => (δ.degree i : ℂ) * d (B.basis i))
  have base (i) : v (B.basis i) = (δ.degree i : ℂ) * d (B.basis i) :=
    B.basis.constr_basis ℤ _ _
  apply (B.mem_leftSpectrum_iff _ _).mpr
  refine ⟨v, fun z => ?_, ?_⟩
  · have nz : d (B.basis a) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) a).ne'
    exact mul_ne_zero (δ.degree a).ne_zero nz ((base a).symm.trans (by rw [z]; rfl))
  · have eq : v.comp (LinearMap.mul ℤ A (B.basis a)) = ((δ.degree a : ℂ) * d (B.basis a)) • v := by
      apply B.basis.ext
      intro j
      change v (B.basis a * B.basis j) = (δ.degree a : ℂ) * d (B.basis a) * v (B.basis j)
      rw [base, mul_mul_mul_comm, ← map_mul d]
      conv => lhs; rw [← B.basis.sum_repr (B.basis a * B.basis j), map_sum]
      conv => rhs; rw [← B.basis.sum_repr (B.basis a * B.basis j), map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : B.coeff a j i = 0
      · unfold PositiveBasis.coeff at hi
        simp [hi]
      · rw [map_smul, base, δ.mul_degree a j i hi, Units.val_mul, map_zsmul]
        simp only [zsmul_eq_mul]
        ring
    exact fun y => DFunLike.congr_fun eq y

include hu gen in
/-- A unit scalar is a peripheral phase precisely when its order
divides the order of the universal degree. -/
theorem peripheral_iff_pow_eq_one (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) :
    (z : ℂ) * (D : ℂ) ∈ B.leftSpectrum (B.basis a) ↔ z ^ (p) = 1 := by
  have build (f : I → ℂ) (phase : ∀ i (n : ℕ), B.basis.repr (B.basis a ^ n) i ≠ 0 →
      f i = (z : ℂ) ^ n) : ∃ δ : B.toPositiveBasis.Grading ℂˣ, δ.degree a = z := by
    have nz (i) : f i ≠ 0 := by
      obtain ⟨n, hn⟩ := gen i
      rw [phase i n hn]
      exact pow_ne_zero n z.ne_zero
    refine ⟨⟨fun i => Units.mk0 (f i) (nz i), ?_⟩, ?_⟩
    · intro i j l hc
      obtain ⟨m, hm⟩ := gen i
      obtain ⟨n, hn⟩ := gen j
      apply Units.ext
      change f l = f i * f j
      rw [phase l _ (B.occurs_pow_add (B.basis_coords_nonneg a) hm hn hc),
        phase i m hm, phase j n hn, pow_add]
    · apply Units.ext
      change f a = (z : ℂ)
      simpa using phase a 1 (by simp)
  constructor
  · intro ev
    obtain ⟨f, ph⟩ := B.peripheral_phase hu (B.basis_coords_nonneg a) gen hz ev
    obtain ⟨δ, e⟩ := build f ph
    have h := congrArg (δ.lift B.toPositiveBasis) (pow_orderOf_eq_one ((γ).degree a))
    rwa [map_pow, PositiveBasis.Grading.lift_degree, e, map_one] at h
  · intro hp
    choose n hn using gen
    obtain ⟨δ, e⟩ := build (fun i => (z : ℂ) ^ n i) (by
      intro i m hm
      have eq := (B.degree_of_power hu a (γ) i (n i) (hn i)).symm.trans
        (B.degree_of_power hu a (γ) i m hm)
      exact_mod_cast (show z ^ n i = z ^ m from pow_eq_pow_of_modEq (pow_eq_pow_iff_modEq.mp eq) hp))
    rw [← e]
    exact B.graded_eigenvalue hu a δ

include hu gen in
/-- The number of peripheral eigenvalues equals the order of the
universal degree. The eigenvalues are counted without multiplicity. -/
theorem imprimitivityIndex_eq_orderOf :
    B.imprimitivityIndex (B.basis a) = (p) := by
  let : Finite B.UniversalGradingGroup :=
    Finite.of_surjective _ (B.universalGrading_faithful hu)
  let : NeZero (p) := ⟨(orderOf_pos _).ne'⟩
  have pos : 0 < (D) := B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) a
  have nd : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  let T := {μ : ℂ // μ ∈ B.leftSpectrum (B.basis a) ∧ ‖μ‖ = (D)}
  let f : rootsOfUnity (p) ℂ → T := fun z =>
    ⟨(z.val : ℂ) * (D : ℂ),
      (B.peripheral_iff_pow_eq_one hu a gen z.val (Complex.norm_eq_one_of_mem_rootsOfUnity
        z.property)).mpr ((mem_rootsOfUnity _ _).mp z.property),
      by rw [norm_mul, Complex.norm_eq_one_of_mem_rootsOfUnity z.property, one_mul,
           Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (Units.ext
    (mul_right_cancel₀ nd (congrArg Subtype.val e)))
  have sur : Function.Surjective f := by
    rintro ⟨μ, ev, nm⟩
    have norm : ‖μ / (D : ℂ)‖ = 1 := by
      rw [norm_div, nm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos, div_self pos.ne']
    let z := Units.mk0 (μ / (D : ℂ)) (norm_pos_iff.mp (norm.symm ▸ zero_lt_one))
    have e : (z : ℂ) * (D : ℂ) = μ := div_mul_cancel₀ _ nd
    have hz := (B.peripheral_iff_pow_eq_one hu a gen z norm).mp (by rw [e]; exact ev)
    exact ⟨⟨z, (mem_rootsOfUnity _ _).mpr hz⟩, Subtype.ext e⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩)).symm.trans (Complex.card_rootsOfUnity _)

include hu gen in
/-- Two powers containing a common constituent are congruent modulo
the imprimitivity index. -/
theorem modEq_of_common_constituent {m n : ℕ} {i : I}
    (hm : B.basis.repr (B.basis a ^ m) i ≠ 0)
    (hn : B.basis.repr (B.basis a ^ n) i ≠ 0) :
    m ≡ n [MOD B.imprimitivityIndex (B.basis a)] := by
  rw [B.imprimitivityIndex_eq_orderOf hu a gen]
  exact pow_eq_pow_iff_modEq.mp ((B.degree_of_power hu a (γ) i m hm).symm.trans
    (B.degree_of_power hu a (γ) i n hn))

end CatLib.BasedRingData
