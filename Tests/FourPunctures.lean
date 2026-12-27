/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:52:01 +08:00
-/
import CatLib.Models.SlTwo.FourPuncturesAMU

/-! # Hyperbolic example on four punctures -/

open CatLib ArtinBraid ArtinBraid.Burau SlTwo.FourPunctures

private def g : GroupOn 4 := generator 4 0 * (generator 4 1)⁻¹

-- Product of an outer half-twist with an inverse inner half-twist.
private theorem hyperbolic : IsPseudoAnosov (ofBraid g) := by
  refine ⟨g,rfl,?_⟩
  unfold g homology
  rw [map_mul,map_inv,fold_generator,fold_generator]
  simp only [zero_ne_one,↓reduceIte,map_mul,map_inv,lift_generator]
  decide

example : ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ a : ℂˣ, IsPrimitiveRoot (a:ℂ) (2*p) →
    ∀ d : ℕ, 0 < d → quantum (a^2) (ofBraid g) ^ d ≠ 1 := by
  obtain ⟨p₀,h⟩ := amu hyperbolic
  exact ⟨p₀,fun p hp a ha => (h p hp a ha).2⟩

-- At the first admissible parameter in the estimate the two states
-- already span a nondegenerate pairing.
example {a : ℂ} (ha : IsPrimitiveRoot a 14) :
    Function.Injective (Matrix.toLin' (gram a)) :=
  LinearMap.ker_eq_bot.mp (radical_eq_bot (p := 7) (by decide) ha)

#print axioms Complex.exists_isPrimitiveRoot_near_I
#print axioms Matrix.eventually_pow_ne_scalar
#print axioms CatLib.ArtinBraid.Burau.matrix_aut
#print axioms CatLib.ArtinBraid.Burau.matrix_I_trace_det
#print axioms CatLib.ArtinBraid.Burau.eventually_infinite_order_of_hyperbolic
#print axioms CatLib.SlTwo.FourPunctures.quantum_ofBraid
#print axioms CatLib.SlTwo.FourPunctures.bracket_crossing
#print axioms CatLib.SlTwo.FourPunctures.amu
