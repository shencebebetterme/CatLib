/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:42:03 +08:00
-/
import CatLib.Models.SlTwo.LowLevelImage

/-! # Small-parameter image tests -/

open CatLib CyclotomicMean
variable {G : Type*} [Group G] {ψ : G → G → ℂˣ} (X : ProjectiveRep ψ)
    {S : Set X.V} {Λ : Set (X.V →ₗ[ℂ] ℂ)}

-- On a line every element acts trivially in the projective image.
example (hd : Module.finrank ℂ X.V ≤ 1) : Set.range (X.conjugation X) = {1} := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    exact X.conjugation_eq_one_of_finrank_le_one hd g
  · rintro (rfl : f = 1)
    exact ⟨1,map_one _⟩

-- Zero and twelfth roots of unity form an admissible family of coefficients.
example (hS : Submodule.span ℂ S = ⊤) (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0)
    (h : ∀ v ∈ S, ∀ ℓ ∈ Λ, ∀ g, ℓ (X.ρ g v) = 0 ∨ ℓ (X.ρ g v)^12 = 1) :
    (Set.range (X.conjugation X)).Finite := by
  refine X.finite_image_of_cyclotomic_norm_sq_le (n := 12) (by decide) hS hΛ X.ρEquiv
    (fun g => ⟨1,fun x => (one_smul ℂ (X.ρ g x)).symm⟩) ?_
  intro v hv ℓ hℓ
  refine ⟨1,fun g => ?_⟩
  change ℓ (X.ρ g v) ∈ R 12 ∧ _
  rcases h v hv ℓ hℓ g with he|he
  · refine ⟨he.symm ▸ zero_mem _,0,?_,by simp⟩
    change ‖ℓ (X.ρ g v)‖ ^ 2 = _
    simp [he]
  · refine ⟨root_mem he,1,?_,by simp⟩
    change ‖ℓ (X.ρ g v)‖ ^ 2 = _
    simp [Complex.norm_eq_one_of_pow_eq_one he (by decide)]

-- At order sixteen a bound on the exponent controls the nonzero lengths.
example {a b : ℂ} (ha : IsPrimitiveRoot a 16) (hb : IsPrimitiveRoot b 16)
    {m B : ℕ} (hm : m ≤ B) (f : HabiroRing ℤ)
    (h : ‖HabiroRing.eval b (hb.isOfFinOrder (by decide)) f‖ ^ 2 = (2 : ℝ)^m) :
    SlTwo.SmallBracketNorm 4 B (HabiroRing.eval a (ha.isOfFinOrder (by decide)) f) :=
  SlTwo.SmallBracketNorm.eval_transfer ha hb f (.inr (.inl ⟨rfl,.inr ⟨m,hm,h⟩⟩))

-- No bound on the exponent is assumed at order twenty-four.
example (hS : Submodule.span ℂ S = ⊤) (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0)
    (hs : ∀ g, X.ρ g '' S = S)
    (h : ∀ x ∈ S, ∀ ℓ ∈ Λ, ℓ x ∈ R 24 ∧ ∃ m : ℕ, ‖ℓ x‖ ^ 2 = (3 : ℝ) ^ m) :
    (Set.range (X.conjugation X)).Finite := by
  refine X.finite_image_of_cyclotomic_norm_sq_pow (n := 24) (p := 3) (by decide)
    (by decide) hS hΛ (fun g => ⟨X.ρEquiv g,hs g,1,fun x => (one_smul ℂ (X.ρ g x)).symm⟩) ?_
  simpa using h

#print axioms CatLib.CyclotomicMean.finite_of_conjugates_le
#print axioms CatLib.norm_sq_eq_of_pow_congruent
#print axioms MonoidHom.finite_range_of_local_coefficients
#print axioms MonoidHom.finite_range_of_cyclotomic_norm_sq_pow
#print axioms LinearEquiv.finite_of_cyclotomic_norm_sq_le
#print axioms CatLib.HabiroRing.norm_sq_eval_eq_int
#print axioms CatLib.HabiroRing.norm_sq_laurent_eq_int
#print axioms CatLib.ProjectiveRep.conjugation_eq_one_of_finrank_le_one
#print axioms CatLib.ProjectiveRep.finite_image_of_cyclotomic_norm_sq_le
#print axioms CatLib.ProjectiveRep.finite_image_of_cyclotomic_norm_sq_pow
#print axioms CatLib.SlTwo.finite_image_of_small_brackets
