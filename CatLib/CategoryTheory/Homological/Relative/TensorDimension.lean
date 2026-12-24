/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:28:29 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.TensorShift

/-! # The three Hom dimensions of FGS Corollary 3.5

The identities are written additively to avoid truncated subtraction
in the natural numbers. Only the two indicated Hom spaces need to be finite.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace AllowableExact
open Bar

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
  {U : C ⥤ D} {L : D ⥤ C} [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (a : L ⊣ U) (k : Type*) [Field k] [Linear k C]


open MonoidalCategory
variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [MonoidalLinear k C]
  [MonoidalCategory D] [U.Monoidal] {K P V L₀ Q : C}
  {j : K ⟶ P} {π : P ⟶ 𝟙_ C} (h : AllowableExact U j π)
  (p : IsProjectiveRelativeTo U P)
  {i : L₀ ⟶ Q} {q : Q ⟶ V} (t : AllowableExact U i q) (s : IsProjectiveRelativeTo U Q)
  (W : C) (n : ℕ)
open Module

include h p in
theorem finrank_tensor_first (V : C) [FiniteDimensional k (P ⟶ W ⊗ Vᘁ)]
    [FiniteDimensional k (K ⟶ W ⊗ Vᘁ)] :
    finrank k (relativeExt a V k W 1) + finrank k (P ⟶ W ⊗ Vᘁ) =
      finrank k (K ⟶ W ⊗ Vᘁ) + finrank k (𝟙_ C ⟶ W ⊗ Vᘁ) := by
  rw [(fromUnit a k V W 1).finrank_eq]
  exact h.finrank_first a k _ p

include h p t s in
theorem finrank_tensor [FiniteDimensional k (P ⟶ shifted K (W ⊗ L₀ᘁ) n)]
    [FiniteDimensional k (K ⟶ shifted K (W ⊗ L₀ᘁ) n)] :
    finrank k (relativeExt a V k W (n+2)) + finrank k (P ⟶ shifted K (W ⊗ L₀ᘁ) n) =
      finrank k (K ⟶ shifted K (W ⊗ L₀ᘁ) n) + finrank k (𝟙_ C ⟶ shifted K (W ⊗ L₀ᘁ) n) := by
  rw [(h.tensorShift a k p t s W n).finrank_eq]
  exact h.finrank_first a k _ p

include h p in
theorem finrank_unit [FiniteDimensional k (P ⟶ shifted K (𝟙_ C) n)]
    [FiniteDimensional k (K ⟶ shifted K (𝟙_ C) n)] :
    finrank k (relativeExt a (𝟙_ C) k (𝟙_ C) (n+1)) + finrank k (P ⟶ shifted K (𝟙_ C) n) =
      finrank k (K ⟶ shifted K (𝟙_ C) n) + finrank k (𝟙_ C ⟶ shifted K (𝟙_ C) n) := by
  rw [(h.unitShift a k p (𝟙_ C) n).finrank_eq]
  exact h.finrank_first a k _ p

/-- Isolate degree two with the unit constraint removed from the coefficient. -/
def unitSecond :
    relativeExt a (𝟙_ C) k (𝟙_ C) 2 ≃ₗ[k] relativeExt a (𝟙_ C) k Kᘁ 1 :=
  (h.unitShift a k p (𝟙_ C) 1).trans
    ((augmented a.counit (𝟙_ C)).targetTransfer k _ 1 (λ_ Kᘁ))

end AllowableExact

end CatLib
