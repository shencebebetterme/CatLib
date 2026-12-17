/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:33:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OppositeLinear
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction
public import CatLib.HopfAlgebra.Opposite

/-! # Opposite tensor products of representation categories (EGNO 5.3.17)

The opposite of Definition 2.1.5 reverses the order of the tensor factors
and keeps the arrows unchanged. The flip of vector spaces intertwines the
tensor actions for the original and reversed coproducts. Restriction along
the antipode then identifies representations of the opposite algebra with
this reversed tensor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory MonoidalOpposite Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u v

section Coopposite
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Bialgebra k H]

/-- Reversing the coproduct changes only the tensor product of representations. -/
def cooppositeEquivalence :
    FiniteModuleRep k (Coopposite H) ≌ (FiniteModuleRep k H)ᴹᵒᵖ :=
  mopEquiv (FiniteModuleRep k H)

instance cooppositeEquivalence_linear : (cooppositeEquivalence k H).functor.Linear k :=
  inferInstanceAs ((mopFunctor (FiniteModuleRep k H)).Linear k)

variable {k H} (X Y : FiniteModuleRep k (Coopposite H))

/-- Flipping factors is equivariant because the coproduct of the algebra
acting on the right side is the transposed coproduct. -/
theorem coopposite_flip_comm (a : H) (t : Y.V ⊗[k] X.V) :
    TensorProduct.comm k Y.V X.V
      ((tensor (show FiniteModuleRep k H from Y) (show FiniteModuleRep k H from X)).ρ a t) =
      (tensor X Y).ρ (Coopposite.of a) (TensorProduct.comm k Y.V X.V t) := by
  induction t with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul y x =>
    rw [TensorProduct.comm_tmul, tensor_ρ_apply_tmul, tensor_ρ_apply_tmul]
    change _ = TensorProduct.map
      ((show FiniteModuleRep k H from X).eval x) ((show FiniteModuleRep k H from Y).eval y)
      (TensorProduct.comm k H H (comul (R := k) a))
    rw [TensorProduct.map_comm]

local notation "F" => CategoryTheory.Equivalence.functor (cooppositeEquivalence k H)

/-- The comparison `F(X) ⊗op F(Y) ≅ F(X ⊗ Y)` sends y ⊗ x to x ⊗ y. -/
def cooppositeTensorIso : (F).obj X ⊗ (F).obj Y ≅ (F).obj (X ⊗ Y) :=
  (isoMk (X := ((F).obj X ⊗ (F).obj Y).unmop) (Y := ((F).obj (X ⊗ Y)).unmop)
    (TensorProduct.comm k Y.V X.V).toModuleIso (coopposite_flip_comm X Y)).mop

variable (k H)

/-- Naturality, compatibility with the associators and both unit laws hold on pure tensors. -/
instance cooppositeEquivalence_monoidal : (cooppositeEquivalence k H).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := cooppositeTensorIso
    μIso_hom_natural_left := fun f Z => by
      apply Quiver.Hom.unmop_inj
      exact hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
    μIso_hom_natural_right := fun Z f => by
      apply Quiver.Hom.unmop_inj
      exact hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
    associativity := fun X Y Z => by
      apply Quiver.Hom.unmop_inj
      exact hom_ext (ModuleCat.hom_ext (TensorProduct.ext_threefold' fun _ _ _ => rfl))
    left_unitality := fun X => by
      apply Quiver.Hom.unmop_inj
      exact hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
    right_unitality := fun X => by
      apply Quiver.Hom.unmop_inj
      exact hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)) }

instance cooppositeEquivalence_inverse_monoidal :
    (cooppositeEquivalence k H).inverse.Monoidal :=
  (cooppositeEquivalence k H).inverseMonoidal

instance cooppositeEquivalence_isMonoidal :
    (cooppositeEquivalence k H).IsMonoidal := by
  let _ := (cooppositeEquivalence k H).inverseMonoidal
  infer_instance

end Coopposite

section Opposite
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
  (h : HasBijectiveAntipode k H)

/-- EGNO 5.3.17(i). Restrict along S : Hᶜᵒᵖ ≃ Hᵒᵖ and reverse tensor products. -/
def oppositeEquivalence : FiniteModuleRep k Hᵐᵒᵖ ≌ (FiniteModuleRep k H)ᴹᵒᵖ :=
  (restrictEquivalence k (MulOpposite.cooppositeEquivOp h).toAlgEquiv).trans
    (cooppositeEquivalence k H)

instance oppositeEquivalence_linear : (oppositeEquivalence h).functor.Linear k :=
  inferInstanceAs ((restrict k (MulOpposite.cooppositeEquivOp h).toBialgHom.toAlgHom ⋙
    (cooppositeEquivalence k H).functor).Linear k)

instance oppositeEquivalence_monoidal : (oppositeEquivalence h).functor.Monoidal := by
  let e := (MulOpposite.cooppositeEquivOp h).toBialgHom
  letI := restrictMonoidal k e
  exact (inferInstance : (restrict k e.toAlgHom ⋙ (cooppositeEquivalence k H).functor).Monoidal)

instance oppositeEquivalence_inverse_monoidal : (oppositeEquivalence h).inverse.Monoidal :=
  (oppositeEquivalence h).inverseMonoidal

instance oppositeEquivalence_isMonoidal : (oppositeEquivalence h).IsMonoidal := by
  let _ := (oppositeEquivalence h).inverseMonoidal
  infer_instance

/-- The H-action is given by restriction along the antipode. -/
theorem oppositeEquivalence_action (X : FiniteModuleRep k Hᵐᵒᵖ) (a : H) :
    ((oppositeEquivalence h).functor.obj X).unmop.ρ a =
      X.ρ (MulOpposite.op (HopfAlgebra.antipode k a)) := rfl

/-- The comparison on the underlying vector spaces is the ordinary flip. -/
theorem oppositeEquivalence_tensorator (X Y : FiniteModuleRep k Hᵐᵒᵖ) (y : Y.V) (x : X.V) :
    (Functor.LaxMonoidal.μ (oppositeEquivalence h).functor X Y).unmop.hom.hom (y ⊗ₜ[k] x) =
      x ⊗ₜ[k] y := rfl

end Opposite
end CatLib.FiniteModuleRep
