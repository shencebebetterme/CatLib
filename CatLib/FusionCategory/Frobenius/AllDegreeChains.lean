/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:05:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndMiddleBar

/-! # Ordinary Hochschild chains of the invariant algebra

Use left-associated algebraic tensor powers, with the coefficient at the
left. Multiplication of two invariants is their tensor followed by the
algebra multiplication. The construction works even for infinite-dimensional
spaces of invariants.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits
open scoped IndTensor TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (B : Ind C) [MonObj B]
local notation "P" => Bimod.regular (Mon.mk B)
local notation "R" => (𝟙_ (Ind C) ⟶ B)
local notation "I" => (LinearMap.id : R →ₗ[ℂ] R)

/-- The tensor power of the algebra of invariants with n+1 factors. -/
def ordinaryChains : ℕ → ModuleCat ℂ
  | 0 => ModuleCat.of ℂ R
  | n+1 => ModuleCat.of ℂ (ordinaryChains n ⊗[ℂ] R)

local notation "W" => ordinaryChains B

/-- Left multiplication on the initial coefficient. -/
def ordinaryLeft : (n : ℕ) → R ⊗[ℂ] W n →ₗ[ℂ] W n
  | 0 => invMulLinear B ℂ
  | n+1 => invExtend B ℂ (ordinaryLeft n)

/-- Append a new adjacent face, sliding the old faces past the final factor. -/
def appendAdjacent (M : ModuleCat ℂ) (n : ℕ) (f : M ⊗[ℂ] R →ₗ[ℂ] M) :
    (M ⊗[ℂ] R) ⊗[ℂ] R →ₗ[ℂ] M ⊗[ℂ] R :=
  TensorProduct.map f I + (-1 : ℤ) ^ (n+1) • invRight B ℂ M

/-- Alternating sum of adjacent multiplication faces, before the cyclic face. -/
def ordinaryAdjacent : (n : ℕ) → W (n+1) →ₗ[ℂ] W n
  | 0 => invMulLinear B ℂ
  | n+1 => appendAdjacent B (W n) n (ordinaryAdjacent n)

def appendCyclic (M : ModuleCat ℂ) (n : ℕ) (f : M ⊗[ℂ] R →ₗ[ℂ] M)
    (l : R ⊗[ℂ] M →ₗ[ℂ] M) : M ⊗[ℂ] R →ₗ[ℂ] M :=
  f + (-1 : ℤ) ^ (n+1) • invCyclic B ℂ l

/-- The Hochschild differential from degree n+1 to n. -/
def ordinaryBoundary (n : ℕ) : W (n+1) →ₗ[ℂ] W n :=
  appendCyclic B (W n) n (ordinaryAdjacent B n) (ordinaryLeft B n)

/-- Tensor the n+1 separate unit morphisms to give an invariant chain. -/
def insertChains : (n : ℕ) → W n →ₗ[ℂ] chains B P n
  | 0 => I
  | n+1 => (pairLinear ℂ (word B P n).X B).comp (TensorProduct.map (insertChains n) I)

theorem insertChains_tmul (n : ℕ) (x : W n) (a : R) :
    insertChains B (n+1) (x ⊗ₜ[ℂ] a) = pair (insertChains B n x) a := by
  change (pairLinear ℂ (word B P n).X B) (TensorProduct.map (insertChains B n) I
      (x ⊗ₜ[ℂ] a)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, pairLinear_tmul]

theorem insertChains_injective (n : ℕ) : Function.Injective (insertChains B n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih =>
    exact (pairLinear_injective (word B P n).X B).comp
      (TensorProduct.map_injective_of_flat_flat (insertChains B n) I ih Function.injective_id)

/-- Projecting each inner slot onto its tensor-unit summands yields
precisely the kind of vectors produced by ordinary insertion. -/
theorem selected_insertChains (n : ℕ) (x : chains B P n) :
    x ≫ selectSlots B P (unitPart B) n ∈ LinearMap.range (insertChains B n) := by
  induction n with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    exact selected_extend (X := (word B P n).X) (B := B)
      (selectSlots B P (unitPart B) n) (insertChains B n) ih x

end CatLib.Frobenius.Hochschild.Bar
