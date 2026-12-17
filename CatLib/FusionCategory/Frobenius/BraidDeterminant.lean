/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:24:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CrossingPeriod
public import Mathlib.Algebra.Polynomial.Roots

/-! # Finite determinant image for colored disk braids

The determinant estimate applies to every representation factoring
through the action on the block, hence to any constituent. No choice
of a semisimple decomposition is required.
-/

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

theorem pure_le_stabilizer (w : Fin n → I) :
    (endpointPerm n).ker ≤ stabilizer w := by
  intro b hb
  change w ∘ endpointPerm n b = w
  rw [MonoidHom.mem_ker.mp hb]
  rfl

variable [Fintype (SimpleClass C)] (r : RibbonStructure C)
    (F : I → C) [HasBiproduct F] (w : Fin n → I) (S : C)
    {L : Type*} [AddCommGroup L] [Module ℂ L]
    (ρ : stabilizer w →* Module.End ℂ L)
    (hk : ∀ c, multiplicityAction w ℂ F S c = 1 → ρ c = 1)

include hk in
theorem determinant_period (c : stabilizer w) :
    LinearMap.det (ρ c) ^ (Nat.card (Equiv.Perm (Fin n)) * ribbonTwistLevel r) = 1 := by
  apply scalar_exponent (pure_le_stabilizer w) (LinearMap.det.comp ρ) _ c
  intro g hg
  rw [← map_pow,MonoidHom.comp_apply,hk _ (colored_period r F w S g hg),map_one]

include hk r in
theorem finite_determinant :
    (Set.range fun c => LinearMap.det (ρ c)).Finite := by
  apply (Polynomial.nthRootsFinset (Nat.card (Equiv.Perm (Fin n)) * ribbonTwistLevel r)
    (1 : ℂ)).finite_toSet.subset
  rintro _ ⟨c,rfl⟩
  exact (Polynomial.mem_nthRootsFinset (Nat.mul_pos Nat.card_pos (ribbonTwistLevel_pos r)) _).mpr
    (determinant_period r F w S ρ hk c)

include r in
theorem finite_determinant_subspace (i : L →ₗ[ℂ] (S ⟶ word F w)) (hi : Function.Injective i)
    (he : ∀ c v, i (ρ c v) = multiplicityAction w ℂ F S c (i v)) :
    (Set.range fun c => LinearMap.det (ρ c)).Finite := by
  apply finite_determinant r F w S ρ
  intro c hc
  apply LinearMap.ext
  intro v
  apply hi
  rw [he,hc]
  rfl

end CatLib.Frobenius.ColoredBraid
