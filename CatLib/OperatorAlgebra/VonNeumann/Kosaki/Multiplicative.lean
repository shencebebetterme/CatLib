/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.VonNeumann.Kosaki.Value

@[expose] public section
/-
The index of Kosaki along a chain of factors.
-/

/-!
# The index of Kosaki along a chain of factors

## Main results

* `CatLib.Subfactor.kosakiIndex_eq_one_iff`: the index is `1` only for equal factors.
* `CatLib.Subfactor.kosakiIndex_comp`: the index is multiplicative.
-/

universe u

open scoped ENNReal
open VonNeumannAlgebra CatLib.Subfactor

namespace CatLib.Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M P : VonNeumannAlgebra H} {E F : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- The composite of normal expectations is normal. -/
theorem IsNormalOn.comp (hE : IsNormalOn M E) (hF : IsNormalOn P F) (h : IsExpectation M P F) :
    IsNormalOn P (E ∘ F) := by
  intro s hs hne hdir x hx
  rw [Set.image_comp]
  refine hE (F '' s) ?_ (hne.image F) ?_ _ (hF s hs hne hdir x hx)
  · rintro _ ⟨y, hy, rfl⟩
    exact h.map_mem (hs hy)
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hyw, hzw⟩ := hdir y hy z hz
    exact ⟨F w, ⟨w, hw, rfl⟩,
      CatLib.Subfactor.kosakiIndex.expectation_le_expectation h (hs hy) (hs hw) hyw,
      CatLib.Subfactor.kosakiIndex.expectation_le_expectation h (hs hz) (hs hw) hzw⟩

/-- The composite of faithful expectations is faithful. -/
theorem IsFaithfulOn.comp (hE : IsFaithfulOn M E) (hF : IsFaithfulOn P F)
    (h : IsExpectation M P F) : IsFaithfulOn P (E ∘ F) := by
  intro x hx h0
  have hxx : star x * x ∈ P := mul_mem (star_mem hx) hx
  have h1 : 0 ≤ F (star x * x) := h.map_nonneg hxx (star_mul_self_nonneg x)
  set y := CFC.sqrt (F (star x * x))
  have hy : y * y = F (star x * x) := CFC.sqrt_mul_sqrt_self _ h1
  have hys : star y = y := (CFC.sqrt_nonneg _).isSelfAdjoint
  refine hF x hx ?_
  rw [← hy, hE y (sqrt_mem M (h.map_mem hxx)) (by rw [hys, hy]; exact h0), mul_zero]

end CatLib.Subfactor

namespace CatLib.Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] {N M P : VonNeumannAlgebra H} {E F : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- The index is `1` only for equal factors. -/
theorem kosakiIndex_eq_one_iff (hN : N.IsFactor) (hM : M.IsFactor) (hE : IsExpectation N M E)
    (hn : IsNormalOn M E) (hf : IsFaithfulOn M E) : kosakiIndex N M E = 1 ↔ N = M := by
  rw [kosakiIndex_eq_factorBasisIndex hN hM hE hn hf, factorBasisIndex_eq_quasiBasisIndex hN hM hE]
  exact quasiBasisIndex_eq_one_iff hE

/-- The index is multiplicative. -/
theorem kosakiIndex_comp (hN : N.IsFactor) (hM : M.IsFactor) (hP : P.IsFactor)
    (hE : IsExpectation N M E) (hnE : IsNormalOn M E) (hfE : IsFaithfulOn M E)
    (hF : IsExpectation M P F) (hnF : IsNormalOn P F) (hfF : IsFaithfulOn P F) :
    kosakiIndex N P (E ∘ F) = kosakiIndex M P F * kosakiIndex N M E := by
  rw [kosakiIndex_eq_factorBasisIndex hN hM hE hnE hfE, kosakiIndex_eq_factorBasisIndex hM hP hF hnF hfF,
    kosakiIndex_eq_factorBasisIndex hN hP (hE.comp hF) (hnE.comp hnF hF) (hfE.comp hfF hF),
    factorBasisIndex_eq_quasiBasisIndex hN hP (hE.comp hF), factorBasisIndex_eq_quasiBasisIndex hM hP hF,
    factorBasisIndex_eq_quasiBasisIndex hN hM hE]
  exact quasiBasisIndex_comp hE hF fun z hz hc => hM z hz (mem_commutant_iff.2 hc)

end CatLib.Subfactor
