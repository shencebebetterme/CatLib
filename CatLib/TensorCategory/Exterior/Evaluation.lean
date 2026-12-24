/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:08:42 +08:00
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Evaluation of a linear functor on finite sums of one object

If `U` has only scalar endomorphisms, the value of a linear functor
on the additive closure of `U` is recovered from its value on `U`.
This is the linear algebra step in FGS Example 2.4.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe w
variable (k : Type*) [CommRing k] {C : Type*} [Category* C] [Preadditive C]
  [Linear k C] (F : C ⥤ ModuleCat.{w} k) [F.Additive] [F.Linear k]
  (U X : C)
open scoped TensorProduct
namespace LinearEvaluation

/-- The natural map given by evaluation of an arrow. -/
def applyHom : (F.obj U ⊗[k] (U ⟶ X)) →ₗ[k] F.obj X :=
  TensorProduct.lift (LinearMap.flip
    { toFun := fun f => (F.map f).hom
      map_add' := fun _ _ => by rw [F.map_add]; rfl
      map_smul' := fun r f => by rw [F.map_smul]; rfl })

theorem applyHom_tmul (v : F.obj U) (f : U ⟶ X) :
    applyHom k F U X (v ⊗ₜ[k] f) = F.map f v := rfl

variable {U X} {ι : Type*} [Fintype ι]
  (p : ι → (X ⟶ U)) (q : ι → (U ⟶ X)) (e : ∑ i, p i ≫ q i = 𝟙 X)

/-- Recover an element from its components. -/
def components : F.obj X →ₗ[k] (F.obj U ⊗[k] (U ⟶ X)) :=
  ∑ i, (TensorProduct.mk k (F.obj U) (U ⟶ X)).flip (q i) ∘ₗ (F.map (p i)).hom

omit [F.Additive] [F.Linear k] in
theorem components_apply (x : F.obj X) :
    components k F p q x = ∑ i, (F.map (p i) x) ⊗ₜ[k] q i := by
  rw [components, LinearMap.sum_apply]
  rfl

include e in
theorem applyHom_components (x : F.obj X) :
    applyHom k F U X (components k F p q x) = x := by
  rw [components_apply, map_sum]
  simp only [applyHom_tmul, ← ModuleCat.comp_apply, ← F.map_comp]
  change ∑ i, (F.map (p i ≫ q i)).hom x = x
  rw [← LinearMap.sum_apply, ← ModuleCat.hom_sum, ← F.map_sum, e, F.map_id]
  rfl

variable (s : ∀ f : U ⟶ U, ∃ c : k, f = c • 𝟙 U)

include s e in
theorem components_applyHom (x : F.obj U ⊗[k] (U ⟶ X)) :
    components k F p q (applyHom k F U X x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul v f =>
    rw [applyHom_tmul, components_apply]
    calc
      _ = ∑ i, v ⊗ₜ[k] (f ≫ p i ≫ q i) := by
        apply Finset.sum_congr rfl
        intro i _
        obtain ⟨c,hc⟩ := s (f ≫ p i)
        rw [← ModuleCat.comp_apply, ← F.map_comp, ← assoc, hc, F.map_smul, F.map_id,
          Linear.smul_comp, id_comp]
        exact TensorProduct.smul_tmul c v (q i)
      _ = _ := by rw [← TensorProduct.tmul_sum, ← Preadditive.comp_sum, e, comp_id]

include s e in
theorem bijective : Function.Bijective (applyHom k F U X) :=
  ⟨Function.LeftInverse.injective (components_applyHom k F p q e s),
    Function.RightInverse.surjective (applyHom_components k F p q e)⟩

end LinearEvaluation

end CatLib
