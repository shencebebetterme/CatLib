/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:18:31 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.DiagonalDual

/-! # The principal block projector fixes the integral and the counit
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra QuasitriangularStructure
open scoped RingTheory.LinearMap ModuleCat
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "T" => FiniteModuleRep k (B)
local notation "δ₀" => Bialgebra.comulAlgHom k H
local notation "U" => restrict k (δ₀)
local notation "I" => FiniteModuleRep.unit k (B)
local notation "A" => regularBimodule k H
local notation "E" => augmentation k H
local notation "𝜀" => counit (R := k)
open Module


variable {X : FiniteModuleRep k (H ⊗[k] H)} (r : Retract X (regularBimodule k H))
local notation "P" => r.r ≫ r.i
local notation "ε₀" => Bialgebra.counitAlgHom k H

theorem principal_augmentation (c : IsRelativeCover (U) (r.i ≫ E)) : (P) ≫ E = E := by
  obtain ⟨a, h⟩ := block_scalar k H (Retract.ofIso (Iso.refl (A))) ((P) ≫ E)
  change a • (𝟙 (A) ≫ E) = _ at h
  rw [id_comp] at h
  have e : a = 1 := by
    apply smul_left_injective k ((block_cover_iff k H r).mp c).2
    dsimp only
    rw [← Linear.comp_smul, h, ← assoc, ← assoc, r.retract, id_comp, one_smul]
  rw [← h, e, one_smul]

theorem principal_augmentation_apply (c : IsRelativeCover (U) (r.i ≫ E)) (x : H) :
    (𝜀) (endMap k H (P) x) = (𝜀) x := by
  have e := congrArg (fun f => f.hom.hom x) (principal_augmentation k H r c)
  rw [← augmentation_apply, ← augmentation_apply k H x]
  exact e

theorem principal_integral (c : IsRelativeCover (U) (r.i ≫ E)) {t : H}
    (ht : t ∈ leftIntegrals (ε₀)) : endMap k H (P) t = t := by
  rw [end_right, ht]
  change (𝜀) (endMap k H (P) 1) • t = t
  rw [principal_augmentation_apply k H r c]
  exact (congrArg (· • t) (map_one (ε₀))).trans (one_smul k t)

theorem principal_transpose (c : IsRelativeCover (U) (r.i ≫ E)) :
    (rightAdjointMate (P)).hom.hom (counit (R := k) («A» := H)) =
      counit (R := k) («A» := H) := by
  apply LinearMap.ext
  intro x
  exact (rightAdjointMate_apply (P) _ x).trans (principal_augmentation_apply k H r c x)

theorem augmentation_ne_zero_of_integral {t : H} (ht : t ∈ leftIntegrals (ε₀))
    (nz : t ≠ 0) (g : A ⟶ A) (e : endMap k H g t = t) : g ≫ E ≠ 0 := by
  intro f
  have z : (𝜀) (endMap k H g 1) = 0 := by
    rw [← augmentation_apply]
    exact congrArg (fun h => h.hom.hom (1 : H)) f
  rw [end_right, ht] at e
  change (𝜀) (endMap k H g 1) • t = t at e
  rw [z, zero_smul] at e
  exact nz e.symm

end Diagonal

end CatLib.FiniteModuleRep
