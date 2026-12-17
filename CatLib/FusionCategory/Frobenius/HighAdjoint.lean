/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:26:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjointTrace
public import CatLib.FusionCategory.Frobenius.HighPureCharacters

/-! # Integral traces on the conjugation blocks of §4 suffice -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory Limits ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type*} {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] {n : ℕ}

open FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts

variable [Fintype I] (F : I → C)

/-- Test the conjugation action on the endomorphisms of the block. -/
def HighAdjoint : Prop :=
  ∃ M : ℕ, ∀ (n : ℕ) (w : Fin n → I), (∀ i, M ≤ content w i) →
    ∀ c : stabilizer w, endpointPerm n c.val = 1 →
      IsIntegral ℤ (LinearMap.trace ℂ _
        (blockEquiv (multiplicityAction w ℂ F (𝟙_ C)) c).conj.toLinearMap)

theorem adjoint_of_pure (h : HighPureCharacters F) : HighAdjoint F := by
  obtain ⟨M,ht⟩ := h
  refine ⟨M,?_⟩
  intro n w hw c hc
  rw [trace_conjugation]
  exact (ht n w hw c hc).mul (ht n w hw c⁻¹
    (by change endpointPerm n (c.val⁻¹) = 1; rw [map_inv,hc,inv_one]))

variable (r : RibbonStructure C)

include r in
theorem pure_of_adjoint (h : HighAdjoint F) : HighPureCharacters F := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨M,ht⟩ := h
  refine ⟨M,?_⟩
  intro n w hw c hc
  apply integral_of_conjugation _ c
  · apply IsIntegral.of_pow (Nat.mul_pos (Nat.card_pos (α := Equiv.Perm (Fin n)))
      (ribbonTwistLevel_pos r))
    rw [determinant_period r F w (𝟙_ C) _ (fun _ h => h)]
    exact isIntegral_one
  · intro m _
    apply ht n w hw
    change endpointPerm n (c.val ^ m) = 1
    rw [map_pow,hc,one_pow]

include r in
theorem adjoint_iff [Fintype (SimpleClass C)] :
    HighAdjoint (SimpleClass.rep (C := C)) ↔ SimpleSpectrum C :=
  (show HighAdjoint (SimpleClass.rep (C := C)) ↔ HighPureCharacters SimpleClass.rep from
    ⟨pure_of_adjoint _ r,adjoint_of_pure _⟩).trans (high_pure_iff.trans simple_iff.symm)

end CatLib.Frobenius.ColoredBraid
