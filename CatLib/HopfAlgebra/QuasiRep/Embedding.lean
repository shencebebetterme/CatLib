/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:00:44 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Monoidal
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction

/-! # Restriction along a quasi-bialgebra homomorphism (EGNO 5.12.5 and 6.2.6)

The map preserves the counit, coproduct and associator strictly. Consequently
the identity comparisons make restriction of scalars strong monoidal. No choice
of a quasi-antipode or compatibility with such a choice is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra
open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type u} {B : Type v} {H : Type w} [Field k] [Ring B] [Algebra k B]
    [Ring H] [Algebra k H]

/-- A homomorphism in the sense of EGNO 5.12.5, preserving Φ as a three-tensor. -/
structure Hom (Q : QuasiBialgebra k B) (R : QuasiBialgebra k H) where
  /-- The underlying unital algebra homomorphism. -/
  toAlgHom : B →ₐ[k] H
  counit : ∀ b, R.counit (toAlgHom b) = Q.counit b
  delta : ∀ b, Algebra.TensorProduct.map toAlgHom toAlgHom (Q.delta b) = R.delta (toAlgHom b)
  associator : Algebra.TensorProduct.map toAlgHom (Algebra.TensorProduct.map toAlgHom toAlgHom)
    Q.associator.val = R.associator.val

/-- An injective quasi-bialgebra homomorphism, presenting a subalgebra of the target. -/
structure Embedding (Q : QuasiBialgebra k B) (R : QuasiBialgebra k H) extends Q.Hom R where
  injective : Function.Injective toAlgHom

namespace Hom
variable {Q : QuasiBialgebra k B} {R : QuasiBialgebra k H} (f : Q.Hom R)
local notation "F" => restrict k f.toAlgHom

/-- Restriction preserves the unit since the characters agree. -/
def restrictUnitIso : Q.unit ≅ (F).obj R.unit :=
  isoMk (Iso.refl (𝟙_ (ModuleCat.{u} k))) (fun b r => by
    change Q.counit b * (show k from r) = R.counit (f.toAlgHom b) * (show k from r)
    rw [f.counit])

variable (X Y Z : FiniteModuleRep k H)

/-- Tensor products before and after restriction have the same action. -/
theorem restrict_tensor_action (b : B) :
    (Q.tensor ((F).obj X) ((F).obj Y)).ρ b = (R.tensor X Y).ρ (f.toAlgHom b) := by
  refine TensorProduct.ext' fun (x : X.V) (y : Y.V) => ?_
  refine (Q.tensor_ρ_apply_tmul ((F).obj X) ((F).obj Y) b x y).trans ?_
  refine Eq.trans ?_ (R.tensor_ρ_apply_tmul X Y (f.toAlgHom b) x y).symm
  rw [← f.delta]
  change _ = TensorProduct.map (X.eval x) (Y.eval y)
    (TensorProduct.map f.toAlgHom.toLinearMap f.toAlgHom.toLinearMap (Q.delta b))
  rw [TensorProduct.map_map]
  rfl

/-- The tensor comparison is the identity on the underlying vector space. -/
def restrictTensorIso :
    Q.tensor ((F).obj X) ((F).obj Y) ≅ (F).obj (R.tensor X Y) :=
  isoMk (Iso.refl (X.V ⊗ Y.V)) fun b t => LinearMap.congr_fun (f.restrict_tensor_action X Y b) t

/-- Preservation of Φ identifies the two associators on the underlying vector spaces. -/
theorem restrict_associator :
    (Q.associatorIso ((F).obj X) ((F).obj Y) ((F).obj Z)).hom.hom =
      (R.associatorIso X Y Z).hom.hom := by
  refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z => ?_)
  refine (Q.associatorIso_hom_apply ((F).obj X) ((F).obj Y) ((F).obj Z) x y z).trans ?_
  refine Eq.trans ?_ (R.associatorIso_hom_apply X Y Z x y z).symm
  rw [← f.associator]
  let e := f.toAlgHom.toLinearMap
  change _ = TensorProduct.map (X.eval x) (TensorProduct.map (Y.eval y) (Z.eval z))
    (TensorProduct.map e (TensorProduct.map e e) Q.associator.val)
  rw [TensorProduct.map_map, ← TensorProduct.map_comp]
  rfl

/-- The restriction functor is strong monoidal for the specified quasi-bialgebra structures. -/
@[instance_reducible] def restrictMonoidal :
    letI := Q.monoidalCategory
    letI := R.monoidalCategory
    (F).Monoidal := by
  letI := Q.monoidalCategory
  letI := R.monoidalCategory
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := f.restrictUnitIso
    μIso := f.restrictTensorIso
    μIso_hom_natural_left := fun _ _ => hom_ext rfl
    μIso_hom_natural_right := fun _ _ => hom_ext rfl
    associativity := fun X Y Z => by
      apply hom_ext
      change (𝟙 (X.V ⊗ Y.V) ⊗ₘ 𝟙 Z.V) ≫ 𝟙 _ ≫ (R.associatorIso X Y Z).hom.hom =
        (Q.associatorIso ((F).obj X) ((F).obj Y) ((F).obj Z)).hom.hom ≫
          (𝟙 X.V ⊗ₘ 𝟙 (Y.V ⊗ Z.V)) ≫ 𝟙 _
      erw [id_tensorHom_id (X.V ⊗ Y.V) Z.V, id_tensorHom_id X.V (Y.V ⊗ Z.V)]
      exact (f.restrict_associator X Y Z).symm
    left_unitality := fun X => by
      apply hom_ext
      change (λ_ X.V).hom = (𝟙 (𝟙_ (ModuleCat.{u} k)) ⊗ₘ 𝟙 X.V) ≫ 𝟙 _ ≫ (λ_ X.V).hom
      rw [id_tensorHom_id]
      rfl
    right_unitality := fun X => by
      apply hom_ext
      change (ρ_ X.V).hom = (𝟙 X.V ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k))) ≫ 𝟙 _ ≫ (ρ_ X.V).hom
      rw [id_tensorHom_id]
      rfl }

end Hom

end CatLib.QuasiBialgebra
