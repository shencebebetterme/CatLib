/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:03:34 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ToEnvelope
public import CatLib.CategoryTheory.Homological.Bar.InternalHochschild

/-! # The linear equivalence between enveloping modules and bimodules
-/

@[expose] public section
noncomputable section
namespace CatLib.Enveloping
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra
universe u
open AugmentedHochschild MonoidalCategory
variable (k A B : Type u) [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
local notation "R" => A ⊗[k] Bᵐᵒᵖ
local notation "U" => ScalarExtension.ground k (R)
local notation "a₀" => algebraObject k A
local notation "b₀" => algebraObject k B

/-- Commuting with the two actions separately implies linearity for
the tensor product action. -/
theorem intertwine {M N : ModuleCat.{u} (R)} (f : ofModule k A B M ⟶ ofModule k A B N)
    (r : R) (m : M) : f.hom.hom (r • m) = r • (show N from f.hom.hom m) := by
  induction r using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [add_smul, add_smul]
    exact (map_add f.hom.hom (x • m) (y • m)).trans (congrArg₂ (· + ·) hx hy)
  | tmul x y =>
    have left_eq (z : M) : f.hom.hom ((x ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • z) =
        (x ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (show N from f.hom.hom z) :=
      congrArg (fun g : ModuleCat.of k (A ⊗[k] (U).obj M) ⟶ (U).obj N =>
        g.hom (x ⊗ₜ[k] (show (U).obj M from z))) f.left_act_hom
    have right_eq : f.hom.hom (((1 : A) ⊗ₜ[k] y) • m) =
        ((1 : A) ⊗ₜ[k] y) • (show N from f.hom.hom m) :=
      congrArg (fun g : ModuleCat.of k ((U).obj M ⊗[k] B) ⟶ (U).obj N =>
        g.hom ((show (U).obj M from m) ⊗ₜ[k] y.unop)) f.right_act_hom
    rw [show x ⊗ₜ[k] y = (x ⊗ₜ[k] (1 : Bᵐᵒᵖ)) * ((1 : A) ⊗ₜ[k] y) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one],
      mul_smul, mul_smul, left_eq, right_eq]

instance : (toBimodule k A B).Full where
  map_surjective {M N} f :=
    ⟨ModuleCat.ofHom (X := M) (Y := N)
      { toFun := f.hom.hom
        map_add' := map_add f.hom.hom
        map_smul' := intertwine k A B f }, Bimod.Hom.ext rfl⟩

instance : (toBimodule k A B).Faithful where
  map_injective h := (U).map_injective (congrArg Bimod.Hom.hom h)

instance : (toBimodule k A B).IsEquivalence where

def equivalence : ModuleCat.{u} (R) ≌ Bimod (a₀) (b₀) := (toBimodule k A B).asEquivalence

/-- The iterated presentation remembers the right action first. -/
def iterated :
    ModuleCat.{u} (R) ≌ LeftActionModules (RightModules (b₀).X) (a₀).X :=
  (equivalence k A B).trans (Bimodule.actionModuleEquivalence (a₀) (b₀))

scoped instance : (leftActionMonad (RightModules (b₀).X) (a₀).X).toFunctor.Additive where
  map_add := by
    intro X Y f g
    apply Monad.Algebra.Hom.ext
    change (𝟙 (a₀).X ⊗ₘ (f.f + g.f)) = (𝟙 (a₀).X ⊗ₘ f.f) + (𝟙 (a₀).X ⊗ₘ g.f)
    simp only [id_tensorHom, MonoidalPreadditive.whiskerLeft_add]

scoped instance : (leftActionMonad (RightModules (b₀).X) (a₀).X).toFunctor.Linear k where
  map_smul := by
    intro X Y f r
    apply Monad.Algebra.Hom.ext
    change (𝟙 (a₀).X ⊗ₘ (r • f.f)) = r • (𝟙 (a₀).X ⊗ₘ f.f)
    simp only [id_tensorHom, MonoidalLinear.whiskerLeft_smul]

instance : (iterated k A B).functor.Additive where
  map_add := by intros; rfl

instance : (iterated k A B).functor.Linear k where
  map_smul := by intros; rfl

end CatLib.Enveloping
