/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:04:15 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SerreSource
public import CatLib.TensorCategory.Module.ActionEnd.TwistNaturality

/-! # Pairing characterization and uniqueness of the relative Serre lineator -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.Serre
open CategoryTheory MonoidalCategory MonoidalLeftAction Category ModuleInternalHom
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
    (ex : IsExactModuleAction C M)
attribute [local instance] additiveRight


theorem pairing_twist {X : C} {m n : M} (u : n ⟶ (doubleDual C).obj X ⊙ₗ obj h ex m) :
    pairing h ex (X ⊙ₗ m) n (u ≫ (twist h ex X m).hom) =
      (source h X m n).hom ≫ liftPair h ex _ m n u ▷ (Xᘁ) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ) := by
  rw [twist_hom,twistEquiv_eq]

theorem twist_unique {X : C} {m : M}
    (w : (doubleDual C).obj X ⊙ₗ obj h ex m ⟶ obj h ex (X ⊙ₗ m))
    (hw : ∀ n (u : n ⟶ (doubleDual C).obj X ⊙ₗ obj h ex m),
      pairing h ex (X ⊙ₗ m) n (u ≫ w) =
        (source h X m n).hom ≫ liftPair h ex _ m n u ▷ (Xᘁ) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ)) :
    w = (twist h ex X m).hom := by
  apply (pairing h ex (X ⊙ₗ m) _).injective
  simpa only [id_comp] using (hw _ (𝟙 _)).trans (pairing_twist h ex (𝟙 _)).symm

end CatLib.ActionEnd.Serre
