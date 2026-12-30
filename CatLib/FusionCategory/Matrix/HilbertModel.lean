/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:22:40 +08:00
-/
module

public import CatLib.FusionCategory.Matrix.Unitary
public import CatLib.FusionCategory.Unitarity.HilbertEquivalence

/-! # A Hilbert model from a unitary trivalent basis -/

@[expose] public section
noncomputable section
namespace FSymbol.Realization
open CategoryTheory MonoidalCategory CatLib
open scoped ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {S : Type*} [Fintype S] [DecidableEq S]
    {N : S → S → S → Prop} [∀ a b c, Decidable (N a b c)]
    {e : S} {F G : S → S → S → S → S → S → ℂ}
    {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Reconstruct a tensor equivalence by matching the trivalent bases and
use the dagger of the corresponding unitary matrix realization. -/
theorem unitaryModel_of_adjoint (P : Realization ℂ C N) {ε : 𝟙_ C ≅ P.X e}
    (u : P.IsUnital e ε) (gen : P.Generates) (eq : P.fSymbol = F)
    (h : FusionMat.Coherent N F G e)
    (r : letI := FusionMat.monoidalCategory N F G e h
         Nonempty (RigidCategory (FusionMat.Obj ℂ S)))
    (adj : ∀ a b c d x y, G a b c d y x = conj (F a b c d x y)) :
    Nonempty (GradedHilbert.UnitaryModel C) := by
  let := h.unitary r adj
  obtain ⟨E,l,⟨m⟩,_⟩ := (FusionMat.realization h).tensor_equivalence P
    ((FusionMat.realization_fSymbol h).trans eq.symm)
    (FusionMat.realization_isUnital h) u (FusionMat.realization_generates h) gen
  apply GradedHilbert.UnitaryModel.of_tensor_equivalence (E := FusionMat.Obj ℂ S)
  exact (TensorCategory.isTensorEquivalent_iff ℂ _ _).mpr
    ⟨E,m,Functor.additive_of_preserves_binary_products _,l⟩

end FSymbol.Realization
