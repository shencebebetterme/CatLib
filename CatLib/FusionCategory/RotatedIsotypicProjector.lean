/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:08:52 +08:00
-/
module

public import CatLib.FusionCategory.IsotypicTracePairing
public import CatLib.FusionCategory.MultiplicityRotation
public import CatLib.TensorCategory.Pivotal.PairingNorm

/-! # Dimension factors for the rotated bases in the averaging formula -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Module
open CatLib.FusionCenter
namespace CatLib.Semisimple
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
variable (X D Y E U : C) [a : ExactPairing X D] [b : ExactPairing Y E]
  [a' : ExactPairing D X] [b' : ExactPairing E Y] [Simple X] [Simple E]

/-- The two dimension factors in (8.75) arise by closing opposite ends of the
same pair of maps. The pairings may be chosen independently. -/
theorem rotate_scalar (f : X ⟶ Y ⊗ U) (g : Y ⊗ U ⟶ X) :
    simpleScalar k E (rotateIn k X D Y E U f ≫ rotateOut k X D Y E U g) * pairingTrace k b b' =
    simpleScalar k X (f ≫ g) * pairingTrace k a a' := by
  let p := rotateIn k X D Y E U f ≫ rotateOut k X D Y E U g
  let q := f ≫ g
  have h : η_ Y E ≫ Y ◁ p ≫ ε_ E Y = η_ X D ≫ q ▷ D ≫ ε_ D X := rotate_trace k X D Y E U f g
  conv_lhs at h => rw [← simpleScalar_smul_id k p]
  conv_rhs at h => rw [← simpleScalar_smul_id k q]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    whiskerLeft_id, id_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h
  change _ • (b.coevaluation' ≫ b'.evaluation') = _ • (a.coevaluation' ≫ a'.evaluation') at h
  rw [pairingTrace_asHom, pairingTrace_asHom, smul_smul, smul_smul] at h
  let := FusionCategory.simpleUnit (C := C) k
  exact smul_left_injective k (id_nonzero (𝟙_ C)) h

/-- After rotation the projection dual to an inclusion acquires the inverse
dimension factor. Equivalently, summing the rotated pairs gives the isotypic
projector multiplied by d⁺(X)/d⁺(Y). -/
theorem rotated_isotypicProjector {ι : Type*} [Fintype ι] (v : Basis ι k (X ⟶ Y ⊗ U))
    (q : ι → (Y ⊗ U ⟶ X)) (hq : ∀ f j, f ≫ q j = v.repr f j • 𝟙 X)
    (hx : pairingTrace k a a' ≠ 0) :
    (pairingTrace k b b' / pairingTrace k a a') •
        ∑ j, rotateOut k X D Y E U (q j) ≫ rotateIn k X D Y E U (v j) =
      (simpleSupportProjector k (· = SimpleClass.of E)).app (U ⊗ D) := by
  let e := rotateIn k X D Y E U
  let d := pairingTrace k b b' / pairingTrace k a a'
  let r := rotateOut k X D Y E U
  have dual (f : E ⟶ U ⊗ D) (j : ι) : f ≫ (d • r (q j)) = (v.map e).repr f j • 𝟙 E := by
    obtain ⟨z,rfl⟩ := e.surjective f
    have h := rotate_scalar k X D Y E U z (q j)
    rw [hq] at h
    have sc (n : k) : simpleScalar k X (n • 𝟙 X) = n := (simpleScalar k X).apply_symm_apply n
    rw [sc] at h
    rw [Linear.comp_smul, ← simpleScalar_smul_id k (e z ≫ r (q j)), smul_smul]
    apply congrArg (· • 𝟙 E)
    change d * _ = v.repr (e.symm (e z)) j
    rw [LinearEquiv.symm_apply_apply]
    dsimp only [d]
    field_simp [hx]
    linear_combination h
  simpa only [Linear.smul_comp, ← Finset.smul_sum, Basis.map_apply, e, d, r] using
    isotypicProjector_of_dualBasis k (v.map e) (fun j => d • r (q j)) dual

end CatLib.Semisimple
