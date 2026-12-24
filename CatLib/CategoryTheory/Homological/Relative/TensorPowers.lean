/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:23:20 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.TensorDimension

/-! # Dimension shifting using any model of the dual syzygy
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Bar Module MonoidalCategory
namespace AllowableExact
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
  {U : C ⥤ D} {L : D ⥤ C} [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (a : L ⊣ U) (k : Type*) [Field k] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [MonoidalLinear k C]
  [MonoidalCategory D] [U.Monoidal] {K P T : C}
  {j : K ⟶ P} {π : P ⟶ 𝟙_ C} (h : AllowableExact U j π)
  (p : IsProjectiveRelativeTo U P) (e : T ≅ (Kᘁ : C)) (n : ℕ)

/-- The tensor power with the unit on the left and `n` right factors.
The recursion matches the direction of the tensor adjunction in FGS §3. -/
abbrev powers (T : C) (n : ℕ) := (fun X => X ⊗ T)^[n] (𝟙_ C)

def powersIso : powers T n ≅ shifted K (𝟙_ C) n := by
  induction n with
  | zero => exact Iso.refl _
  | succ n ih =>
    unfold powers shifted at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih ⊗ᵢ e

include h p e in
/-- The additive form also covers degree one, with the zeroth tensor power. -/
theorem finrank_powers [FiniteDimensional k (P ⟶ shifted K (𝟙_ C) n)]
    [FiniteDimensional k (K ⟶ shifted K (𝟙_ C) n)] :
    finrank k (relativeExt a (𝟙_ C) k (𝟙_ C) (n+1)) + finrank k (P ⟶ powers T n) =
      finrank k (K ⟶ powers T n) + finrank k (𝟙_ C ⟶ powers T n) := by
  have eq (X : C) := (Linear.homCongr k (Iso.refl X) (powersIso e n)).finrank_eq
  rw [eq, eq, eq]
  exact h.finrank_unit a k p n

end AllowableExact

end CatLib
