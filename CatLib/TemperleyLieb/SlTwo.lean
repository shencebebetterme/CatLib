/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, TemperleyLieb/Fusion/Proofs.
-/
module

public import CatLib.TemperleyLieb.KaroubiQuotient
public import CatLib.TemperleyLieb.FusionFunctor
public import CatLib.Models.SlTwo.Fusion

@[expose] public section

namespace CatLib.TemperleyLieb

open CategoryTheory

/-- The positive Temperley–Lieb loop value at level k. -/
noncomputable abbrev loopValue (k : ℕ) : ℂ := ((2 * Real.cos (Real.pi / ((k+2 : ℕ) : ℝ)) : ℝ) : ℂ)

theorem loop_values (k : ℕ) :
    (∀ l : ℕ, l < k + 1 → (Polynomial.Chebyshev.S ℂ l).eval (loopValue k) ≠ 0) ∧
    (Polynomial.Chebyshev.S ℂ ((k + 1 : ℕ) : ℤ)).eval (loopValue k) = 0 :=
  ⟨fun l hl => ChebyshevValues.eval_S_complex_ne_zero (k+2) l (by omega),
    eval_S_two_mul_cos_pi_div_eq_zero (k+2) (by omega)⟩

/-- At level `k` the Jones–Wenzl objects label the simples, and tensor products in the
semisimplification have the truncated Clebsch–Gordan multiplicities. -/
theorem su2_level_k_fusion_rules (k : ℕ) (hk : 1 ≤ k) (δ : ℂ)
    (hδ : δ = ((2 * Real.cos (Real.pi / ((k : ℝ) + 2)) : ℝ) : ℂ)) :
    CatLib.HasSimpleBiproducts (Quotient (karoubiNegligibleRel ℂ δ)) ∧
    (∀ c : ℕ, c ≤ k →
      Simple ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c))) ∧
    (∀ c d : ℕ, c ≤ k → d ≤ k →
      Nonempty ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c) ≅
        (Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ d)) → c = d) ∧
    (∀ S : Quotient (karoubiNegligibleRel ℂ δ), Simple S →
      ∃ c : ℕ, c ≤ k ∧
        Nonempty (S ≅ (Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c))) ∧
    ∀ a b : ℕ, a ≤ k → b ≤ k →
      (∃ B : Limits.Bicone
          (fun c : {c : ℕ // |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
              (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (k : ℤ) - (a : ℤ) - (b : ℤ)) ∧
              (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2]} =>
            (Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c.1)),
        Nonempty B.IsBilimit ∧
          Nonempty ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj
            (karoubiTensor (jwKaroubi ℂ δ a) (jwKaroubi ℂ δ b)) ≅ B.pt)) ∧
      ∀ c : ℕ, c ≤ k →
        Module.rank ℂ
          ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c) ⟶
            (Quotient.functor (karoubiNegligibleRel ℂ δ)).obj
              (karoubiTensor (jwKaroubi ℂ δ a) (jwKaroubi ℂ δ b))) =
          (SlTwo.fusionCoeff k a b c : Cardinal) := by
  have hcast : (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast] at hδ
  subst hδ
  obtain ⟨hΔ,hs⟩ := loop_values k
  obtain ⟨h1, h2, h3, h4⟩ := semisimple_karoubiQuotient ℂ _ (k + 1) hΔ hs
  obtain ⟨o, hsc, h0, hdec⟩ := karoubiQuotient_schur ℂ _ (k + 1) hΔ hs
  have hzero := isZero_functor_obj_jwKaroubi ℂ _ (k + 1) hΔ hs
  refine ⟨h1, fun c hc => h2 ⟨c, by omega⟩, fun c d hc hd h => ?_, fun S hS => ?_,
    fun a b ha hb => ?_⟩
  · exact congrArg Fin.val (h3 ⟨c, by omega⟩ ⟨d, by omega⟩ h)
  · obtain ⟨i, hi⟩ := h4 S hS
    exact ⟨i, by omega, hi⟩
  · obtain ⟨hB, hrank⟩ := fusion_rules_of_schur k hk hΔ o hsc h0 hdec hzero a b ha hb
    refine ⟨hB, fun c hc => ?_⟩
    have : Module.Finite ℂ
        ((Quotient.functor (karoubiNegligibleRel ℂ _)).obj (jwKaroubi ℂ _ c) ⟶
          (Quotient.functor (karoubiNegligibleRel ℂ _)).obj
            (karoubiTensor (jwKaroubi ℂ _ a) (jwKaroubi ℂ _ b))) :=
      (hdec _).some.finite_hom o hsc h0 ⟨c, by omega⟩
    rw [← Module.finrank_eq_rank, hrank c hc]
    simp only [CategoryTheory.Semisimple.fusion_cond_iff, SlTwo.fusionCoeff, Nat.even_iff]
    split_ifs <;> simp <;> omega

end CatLib.TemperleyLieb
