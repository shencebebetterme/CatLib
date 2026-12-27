/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:19:23 +08:00
-/
module

public import CatLib.BraidGroup.BMW.Generic

@[expose] public section

/-!
# Descent of the BMW Markov trace

Starting with the trace over the rational function field, we descend to the integral
Laurent polynomial ring with the loop value inverted. The last-strand spanning theorem
implies that every trace value on this ring lies in it. Base change then gives the
Markov family over arbitrary commutative rings with invertible loop value.
-/

namespace CatLib.BMWAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] {a z : Rˣ}

/-- If the loop value is a unit, scalar-valued Markov families descend through any
injective map of coefficient rings. -/
theorem IsMarkovFamily.exists_of_injective (hδ : IsUnit (delta a z))
    (f : R →+* S) (hf : Function.Injective f)
    {τ : ∀ n, BMWAlgebra S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n →ₗ[S] S}
    (h : IsMarkovFamily _ _ τ) :
    ∃ σ : ∀ n, BMWAlgebra R a z n →ₗ[R] R, IsMarkovFamily a z σ := by
  let : Algebra R S := f.toAlgebra
  obtain ⟨ρ, hρ⟩ := h.exists_of_ringHom f a z (fun r m => by rw [Algebra.smul_def]; rfl)
  let F : R →ₗ[R] S := Algebra.linearMap R S
  have H : ∀ n x, ∃ r, F r = ρ n x :=
    IsMarkovFamily.induction₂ hδ hρ hρ (fun x _ => ∃ r, F r = x)
      ⟨1, map_one f⟩ (by
        rintro _ _ _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
        exact ⟨r + s, map_add F r s⟩) (by
        rintro r _ _ ⟨s, rfl⟩
        exact ⟨r • s, map_smul F r s⟩)
  choose σ hσ using H
  have inj : Function.Injective F := hf
  let T : ∀ n, BMWAlgebra R a z n →ₗ[R] R := fun n =>
    { toFun := σ n
      map_add' := fun x y => inj (by rw [map_add, hσ, hσ, hσ, map_add])
      map_smul' := fun r x => inj (by simp only [RingHom.id_apply, map_smul, hσ]) }
  have ht (n) (x) : F (T n x) = ρ n x := hσ n x
  refine ⟨T, ?_, fun n x => inj ?_, fun n x y => inj ?_, fun n x => inj ?_,
    fun n x => inj ?_, fun n x => inj ?_⟩
  · apply inj
    rw [ht, hρ.one]
    exact (map_one f).symm
  · rw [ht, ht, hρ.tower]
  · rw [ht, ht, hρ.comm]
  · rw [map_smul, map_smul, ht, ht, hρ.mul_g]
  · rw [map_smul, map_smul, ht, ht, hρ.mul_g_inv]
  · rw [map_smul, ht, ht, hρ.mul_e]

/-- Scalar extension of a scalar-valued Markov family along a ring homomorphism. -/
theorem IsMarkovFamily.exists_map (f : R →+* S)
    {τ : ∀ n, BMWAlgebra R a z n →ₗ[R] R} (h : IsMarkovFamily a z τ) :
    ∃ σ : ∀ n, BMWAlgebra S (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n →ₗ[S] S,
      IsMarkovFamily _ _ σ := by
  let : Algebra R S := f.toAlgebra
  exact (h.comp_linearMap (Algebra.linearMap R S) (map_one f)).exists_baseChange (S := S)

open MvPolynomial

/-- Factor two evaluations of integral polynomials through the same localization.
The first evaluation remains injective. -/
theorem exists_common_localization {T : Type*} [CommRing T]
    (g : MvPolynomial (Fin 2) ℤ →+* T) (f : MvPolynomial (Fin 2) ℤ →+* S)
    (hg : Function.Injective g) (p : MvPolynomial (Fin 2) ℤ)
    (hg' : IsUnit (g (X 0 * X 1 * p))) (hf' : IsUnit (f (X 0 * X 1 * p))) :
    ∃ (A : Type) (_ : CommRing A) (u v : Aˣ) (i : A →+* T) (j : A →+* S),
      Function.Injective i ∧ i u = g (X 0) ∧ i v = g (X 1) ∧
      j u = f (X 0) ∧ j v = f (X 1) ∧
      IsUnit (MvPolynomial.eval₂ (Int.castRingHom A) ![(u : A), (v : A)] p) := by
  let w := X 0 * X 1 * p
  let A := Localization.Away w
  let e := algebraMap (MvPolynomial (Fin 2) ℤ) A
  have he : IsUnit (e (X 0) * e (X 1) * e p) := by
    rw [← map_mul, ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit w
  have h := isUnit_of_mul_isUnit_left he
  have h₁ : ∀ x : Submonoid.powers w, IsUnit (g x) := by
    rintro ⟨_, n, rfl⟩
    simp only [map_pow]
    exact hg'.pow n
  have h₂ : ∀ x : Submonoid.powers w, IsUnit (f x) := by
    rintro ⟨_, n, rfl⟩
    simp only [map_pow]
    exact hf'.pow n
  refine ⟨A, inferInstance, (isUnit_of_mul_isUnit_left h).unit,
    (isUnit_of_mul_isUnit_right h).unit, IsLocalization.lift h₁, IsLocalization.lift h₂,
    ?_, IsLocalization.lift_eq _ _, IsLocalization.lift_eq _ _, IsLocalization.lift_eq _ _,
    IsLocalization.lift_eq _ _, ?_⟩
  · rw [IsLocalization.lift_injective_iff]
    intro x y
    rw [hg.eq_iff]
    exact ⟨fun hxy => hg (by rw [← IsLocalization.lift_eq (S := A) h₁ x,
      ← IsLocalization.lift_eq (S := A) h₁ y, hxy]), congrArg _⟩
  · have heq : MvPolynomial.eval₂Hom (Int.castRingHom A) ![e (X 0), e (X 1)] = e := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp
      · intro i
        fin_cases i <;> simp
    change IsUnit (MvPolynomial.eval₂Hom (Int.castRingHom A) ![e (X 0), e (X 1)] p)
    rw [heq]
    exact isUnit_of_mul_isUnit_right he

/-- Clearing both denominators in the loop value. -/
theorem isUnit_delta_iff (a z : Rˣ) :
    IsUnit (delta a z) ↔ IsUnit ((a : R) * a + 1 - a * z) := by
  have h : (a : R) * z * delta a z = (a : R) * a + 1 - a * z := by
    rw [delta, mul_sub, mul_one, mul_mul_mul_comm, Units.mul_inv, mul_one,
      mul_add, Units.mul_inv]
  rw [← h]
  exact ⟨fun hp => (a * z).isUnit.mul hp, isUnit_of_mul_isUnit_right⟩

/-- Over every commutative ring in which the loop value is invertible, the BMW tower
has a unique normalized Markov trace. No characteristic or domain assumption is needed. -/
theorem existsUnique_isMarkovFamily (a z : Rˣ) (hδ : IsUnit (delta a z)) :
    ∃! τ : ∀ n, BMWAlgebra R a z n →ₗ[R] R, IsMarkovFamily a z τ := by
  let K := FractionRing (MvPolynomial (Fin 2) ℚ)
  let e := algebraMap (MvPolynomial (Fin 2) ℚ) K
  let g := e.comp (MvPolynomial.map (Int.castRingHom ℚ))
  let f := MvPolynomial.eval₂Hom (Int.castRingHom R) ![(a : R), (z : R)]
  let p : MvPolynomial (Fin 2) ℤ := X 0 * X 0 + 1 - X 0 * X 1
  have hg : Function.Injective g := (IsFractionRing.injective _ K).comp
    (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int)
  have hg' : IsUnit (g (X 0 * X 1 * p)) := by
    rw [isUnit_iff_ne_zero, Ne, ← map_zero g, hg.eq_iff]
    apply mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
    intro h
    have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℤ))) h
    simp [p] at this
  have hf' : IsUnit (f (X 0 * X 1 * p)) := by
    simpa [p, f] using (a * z).isUnit.mul ((isUnit_delta_iff a z).mp hδ)
  obtain ⟨A, _, u, v, i, j, hi, hu, hv, hu', hv', hδ'⟩ :=
    exists_common_localization g f hg p hg' hf'
  have hiu : ((Units.map (i : A →* K) u : Kˣ) : K) = e (X 0) := by
    simpa [g] using hu
  have hiv : ((Units.map (i : A →* K) v : Kˣ) : K) = e (X 1) := by
    simpa [g] using hv
  have hj : Units.map (j : A →* R) u = a := Units.ext (by simpa [f] using hu')
  have hj' : Units.map (j : A →* R) v = z := Units.ext (by simpa [f] using hv')
  have hd : IsUnit (delta u v) := (isUnit_delta_iff _ _).mpr (by simpa [p] using hδ')
  obtain ⟨_, hK⟩ := exists_isMarkovFamily_fractionRing K _ _ hiu hiv
  obtain ⟨_, hA⟩ := hK.exists_of_injective hd i hi
  have hR := hA.exists_map j
  rw [hj, hj'] at hR
  obtain ⟨τ, hτ⟩ := hR
  exact ⟨τ, hτ, fun _ h => h.ext_of_isUnit hδ hτ⟩

end CatLib.BMWAlgebra
