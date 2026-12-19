/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:53:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Monoidal

/-! # The strong monoidal free functor and the monoidal algebra adjunction -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsMonoidalMonad T]
set_option maxHeartbeats 500000
variable [HasReflexiveCoequalizers C] [Monad.PreservesColimitOfIsReflexivePair T.toFunctor]
attribute [local instance] has preserves
variable [Polyad.TensorExact C]
attribute [local instance] Polyad.TensorExact.left Polyad.TensorExact.right
variable [InvertibleStrength T]
attribute [local instance] InvertibleStrength.left InvertibleStrength.right
attribute [local instance] left_iso right_iso
attribute [local instance] monoidal forget
set_option backward.isDefEq.respectTransparency false

variable (T)

instance forget_epi (A B : T.Algebra) : Epi (μ T.forget A B) := q_epi A B
instance forget_whisker_epi (A B D : T.Algebra) :
    Epi (μ T.forget A B ▷ T.forget.obj D) := whisker_epi A B D.A

@[instance_reducible] def freeLax : T.free.LaxMonoidal := by
  let : (T.free ⋙ T.forget).LaxMonoidal := inferInstanceAs T.toFunctor.LaxMonoidal
  exact laxMonoidalOfComposite T.free T.forget (𝟙 (T.free.obj (𝟙_ C)))
    (fun X Y => (freeIso T X Y).hom)
    (by
      change T.η.app _ ≫ 𝟙 _ = ε T.toFunctor
      rw [comp_id,IsMonoidalMonad.one])
    (freeIso_eq T)

@[instance_reducible, local instance] def free : T.free.Monoidal := by
  let := freeLax T
  let : IsIso (ε T.free) := inferInstanceAs (IsIso (𝟙 (T.free.obj (𝟙_ C))))
  let : ∀ X Y, IsIso (μ T.free X Y) := fun X Y => (freeIso T X Y).isIso_hom
  exact Functor.Monoidal.ofLaxMonoidal T.free

theorem free_unit : ε T.free = 𝟙 (T.free.obj (𝟙_ C)) := rfl

theorem free_tensor (X Y : C) : μ T.free X Y = (freeIso T X Y).hom := rfl

open Functor.OplaxMonoidal Functor.Monoidal

theorem free_inv (X Y : C) : δ T.free X Y = (freeIso T X Y).inv := by
  apply (cancel_epi (μ T.free X Y)).mp
  rw [μ_δ,free_tensor,Iso.hom_inv_id]

theorem free_inv_gen (X Y : C) :
    T.η.app (X ⊗ Y) ≫ (δ T.free X Y).f =
      (T.η.app X ⊗ₘ T.η.app Y) ≫ q (T.free.obj X) (T.free.obj Y) := by
  rw [free_inv]
  exact gen _ _

theorem adjunction : T.adj.IsMonoidal where
  leftAdjoint_ε := by
    have e : η T.free = 𝟙 (T.free.obj (𝟙_ C)) := by
      apply (cancel_epi (ε T.free)).mp
      erw [ε_η,free_unit,id_comp]
      rfl
    erw [e,T.forget.map_id,comp_id,Monad.adj_unit]
    rfl
  leftAdjoint_μ A B := by
    rw [Monad.adj_unit]
    change q A B = T.η.app _ ≫ (δ T.free A.A B.A ≫ times (T.adj.counit.app A) (T.adj.counit.app B)).f
    rw [Monad.Algebra.comp_f,← assoc,free_inv_gen,assoc,natural,tensorHom_comp_tensorHom_assoc]
    rw [Monad.adj_counit]
    change _ = ((T.η.app A.A ≫ A.a) ⊗ₘ (T.η.app B.A ≫ B.a)) ≫ _
    erw [A.unit,B.unit,id_tensorHom_id,id_comp]
    rfl

end CatLib.MonoidalEM
