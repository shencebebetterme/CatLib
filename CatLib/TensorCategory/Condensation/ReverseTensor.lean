/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:00:22 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.Fusion

/-! # The two conventions for the relative tensor product

Right modules acquire a left action using either crossing with the algebra.
DMNO, §3.3, uses the negative crossing in the central induction from `C`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory Limits
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A]

/-- Commutativity also holds for the reverse braiding, `μ ∘ c⁻¹ = μ`. -/
theorem commutative_reverse [IsCommMonObj A] :
    letI := reverseBraiding C
    IsCommMonObj A := by
  have eq := IsCommMonObj.mul_comm' A
  let := reverseBraiding C
  exact ⟨eq⟩

/-- The product `M ⊗₋ N` uses the left action `ρ_N ∘ c_{N,A}⁻¹` on `N`. -/
@[instance_reducible] def negativeMonoidal [IsCommMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)] : MonoidalCategory (RightModules A) := by
  let comm := commutative_reverse A
  letI := reverseBraiding C
  letI := comm
  exact monoidal

section Fusion
variable (k : Type*) [Field k] {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
  (R : D) [MonObj R]

/-- The category `(D_R,⊗₋,R)` is fusion for every connected étale algebra `R`. -/
@[instance_reducible] def negativeFusion (h : IsConnectedEtaleAlgebraObject k R) :
    FusionCategory k (RightModules R) := by
  let := h.1.1
  let comm := commutative_reverse R
  letI := reverseBraiding D
  exact fusion k R ⟨⟨comm, h.1.2⟩, h.2⟩

end Fusion
end CatLib.RightModules
