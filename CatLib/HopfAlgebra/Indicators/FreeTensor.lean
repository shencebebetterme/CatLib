/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:32:20 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.GammaCoaction
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.HopfAlgebra.FiniteAntipode
public import CatLib.FusionCategory.Integrals.Indicator

/-! # Free generators in a tensor product with the regular representation -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.Integrals
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open QuantumDouble
variable (X Y : FiniteModuleRep k H)

/-- The diagonal action on H ⊗ X makes it free on 1 ⊗ X. -/
def extend : (X.V →ₗ[k] Y.V) ≃ (regular k H ⊗ X ⟶ Y) :=
  (dualTensorHomEquiv k X.V Y.V).symm.toEquiv.trans <|
  (TensorProduct.comm k _ _).toEquiv.trans <|
  (regularHomEquiv k H (Y ⊗ dual X)).symm.toEquiv.trans <|
  (tensorRightHomEquiv _ X (dual X) Y).symm

private theorem uncurry_apply (f : regular k H ⟶ Y ⊗ dual X) (x : X.V) :
    ((tensorRightHomEquiv _ X (dual X) Y).symm f).hom.hom ((1 : H) ⊗ₜ[k] x) =
    TensorProduct.rid k Y.V ((_root_.contractLeft k X.V).lTensor Y.V
      (TensorProduct.assoc k Y.V (Module.Dual k X.V) X.V (f.hom.hom (1 : H) ⊗ₜ[k] x))) := rfl

theorem extend_apply (f : X.V →ₗ[k] Y.V) (x : X.V) :
    (extend k H X Y f).hom.hom ((1 : H) ⊗ₜ[k] x) = f x := by
  let E := dualTensorHomEquiv k X.V Y.V
  obtain ⟨t,rfl⟩ := E.surjective f
  change ((tensorRightHomEquiv _ X (dual X) Y).symm ((regularHomEquiv k H _).symm
    (TensorProduct.comm k (Module.Dual k X.V) Y.V (E.symm (E t))))).hom.hom _ = _
  rw [uncurry_apply, LinearEquiv.symm_apply_apply]
  have e (w : (Y ⊗ dual X).V) : ((regularHomEquiv k H _).symm w).hom.hom (1 : H) = w :=
    (regularHomEquiv k H _).apply_symm_apply w
  rw [e]
  induction t with
  | tmul a b => rfl
  | add t s ht hs => simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply, ht, hs]

theorem free_ext {f g : regular k H ⊗ X ⟶ Y}
    (h : ∀ x : X.V, f.hom.hom ((1 : H) ⊗ₜ[k] x) = g.hom.hom ((1 : H) ⊗ₜ[k] x)) :
    f = g := by
  obtain ⟨u,rfl⟩ := (extend k H X Y).surjective f
  obtain ⟨v,rfl⟩ := (extend k H X Y).surjective g
  simp only [extend_apply] at h
  exact congrArg _ (LinearMap.ext h)

end CatLib.HopfIndicator
