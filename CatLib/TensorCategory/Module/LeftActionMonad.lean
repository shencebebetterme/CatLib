/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:18:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.SeparableFunctor
public import CatLib.TensorCategory.Module.ModuleSemisimplicity
public import Mathlib.CategoryTheory.Monoidal.Action.End

/-! # Modules over an algebra acting on a category

For any left action of `C` on `M`, an algebra `A` gives the monad
`m ↦ A ⊙ m`. Its algebras are objects with a left `A`-action. A bimodule
section of multiplication splits this monad, so its algebra category is
semisimple for a finite semisimple base and a linear right-exact action.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite MonObj Limits
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C M : Type*} [Category* C] [Category* M] [MonoidalCategory C] [MonoidalLeftAction C M]

/-- The monad of a separable monoid in endofunctors is separable.
Its two linearity squares are exactly the two whiskered bimodule equations. -/
theorem monadSeparation_ofMon (B : Mon (M ⥤ M)) (h : IsSeparableAlgebraObject B.X) :
    Nonempty (MonadSeparation (Monad.ofMon B)) := by
  obtain ⟨s, hs, sec⟩ := h
  refine ⟨⟨s, fun m => NatTrans.congr_app sec m, ?_, ?_⟩⟩
  · intro m
    have w := NatTrans.congr_app hs.2 m
    change μ[B.X].app m ≫ s.app m = B.X.map (s.app m) ≫ 𝟙 _ ≫ μ[B.X].app (B.X.obj m) at w
    simp only [Category.id_comp] at w
    exact w
  · intro m
    have w := NatTrans.congr_app hs.1 m
    change μ[B.X].app m ≫ s.app m = s.app (B.X.obj m) ≫ 𝟙 _ ≫ B.X.map (μ[B.X].app m) at w
    simp only [Category.id_comp] at w
    exact w

variable (M) (A : C) [MonObj A]

/-- The action monad has unit `m → 𝟙 ⊙ m → A ⊙ m` and multiplication induced by `μ_A`. -/
def leftActionMonad : Monad M :=
  Monad.ofMon ((MonObj.mopEquiv (M ⥤ M)).inverse.obj (((curriedActionMop C M).mapMon).obj (Mon.mk A)))

/-- A left module in `M` is an algebra for the monad `A ⊙ (−)`. -/
abbrev LeftActionModules := (leftActionMonad M A).Algebra

namespace LeftActionModules
variable {M A}

/-- Bundle a left action as an algebra of `A ⊙ (−)`. -/
def ofAction (m : M) [ModObj A m] : LeftActionModules M A where
  A := m
  a := γ[A,m]
  unit := by
    change ((λₗ[C] m).inv ≫ η[A] ⊵ₗ m) ≫ γ[A,m] = _
    rw [Category.assoc, ModObj.one_smul, Iso.inv_hom_id]
  assoc := by
    change ((αₗ A A m).inv ≫ μ[A] ⊵ₗ m) ≫ γ[A,m] = A ⊴ₗ γ[A,m] ≫ γ[A,m]
    rw [Category.assoc, ModObj.mul_smul, Iso.inv_hom_id_assoc]

/-- The structure arrow of a monad algebra is its action `A ⊙ m → m`. -/
@[instance_reducible] def action (P : LeftActionModules M A) : ModObj A P.A where
  smul := P.a
  one_smul := by
    apply (cancel_epi (λₗ[C] P.A).inv).mp
    rw [Iso.inv_hom_id, ← Category.assoc]
    exact P.unit
  mul_smul := by
    apply (cancel_epi (αₗ A A P.A).inv).mp
    rw [Iso.inv_hom_id_assoc, ← Category.assoc]
    exact P.assoc

variable (M A)

/-- The section of `A ⊗ A → A` induces a natural section of monad multiplication
`A ⊙ (A ⊙ m) → A ⊙ m`. -/
theorem separation (h : IsSeparableAlgebraObject A) : Nonempty (MonadSeparation (leftActionMonad M A)) := by
  let F := curriedActionMop C M
  let B := F.mapMon.obj (Mon.mk A)
  have sep : IsSeparableAlgebraObject B.X := h.map F A
  exact monadSeparation_ofMon ((MonObj.mopEquiv (M ⥤ M)).inverse.obj B) (sep.unmop B.X)

variable [Abelian M] (k : Type*) [Field k] [Linear k M] [FiniteAbelianCategory k M]
  [(actionLeft M A).Additive] [PreservesFiniteColimits (actionLeft M A)]

instance : ((leftActionMonad M A) : M ⥤ M).Additive := inferInstanceAs (actionLeft M A).Additive
instance : PreservesFiniteColimits ((leftActionMonad M A) : M ⥤ M) :=
  inferInstanceAs (PreservesFiniteColimits (actionLeft M A))

include k in
/-- For a separable acting algebra, all left modules in a finite semisimple
abelian category are finite direct sums of simple left modules. -/
theorem semisimple (h : IsSeparableAlgebraObject A) (ss : ∀ m : M, IsFiniteSemisimple m)
    (P : LeftActionModules M A) : IsFiniteSemisimple P :=
  (separation M A h).some.semisimple k ss P

end LeftActionModules
end CatLib
