/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:40:36 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.MatrixFunctor
public import CatLib.HopfAlgebra.FiniteModuleRep.MatrixMultiplicity

/-! # Matrix Morita equivalence in finite dimension (EGNO 7.10.7(i))

Every intertwiner between spaces of the form `V ⊗ W` acts on the first
factor alone. The rank-one multiplicity space supplies essential surjectivity.
The equivalence works over an arbitrary field and allows the defining
module to live in a larger universe.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
universe u v

variable (k : Type u) (W : Type v) [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {V U : FGModuleCat.{u} k}

theorem matrixFunctor_hom_ext {X : FiniteModuleRep k (Module.End k W)}
    {f g : (matrixFunctor k W).obj V ⟶ X}
    (h : ∀ (x : V) (w : W), f.hom.hom ((matrixTensorEquiv k W V).symm (x ⊗ₜ[k] w)) =
      g.hom.hom ((matrixTensorEquiv k W V).symm (x ⊗ₜ[k] w))) : f = g := by
  apply hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨z, rfl⟩ := (matrixTensorEquiv k W V).symm.surjective z
  induction z using TensorProduct.inductionOn with
  | tmul x w => exact h x w
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

instance matrixFunctor_additive : (matrixFunctor k W).Additive where
  map_add {V U} f g := by
    apply matrixFunctor_hom_ext
    intro x w
    change _ = ((matrixFunctor k W).map f).hom.hom _ + ((matrixFunctor k W).map g).hom.hom _
    rw [matrixFunctor_map_tmul, matrixFunctor_map_tmul, matrixFunctor_map_tmul]
    change (matrixTensorEquiv k W U).symm ((f.hom.hom x + g.hom.hom x) ⊗ₜ[k] w) = _
    rw [TensorProduct.add_tmul, map_add]

instance matrixFunctor_linear : (matrixFunctor k W).Linear k where
  map_smul {V U} f r := by
    apply matrixFunctor_hom_ext
    intro x w
    change _ = r • ((matrixFunctor k W).map f).hom.hom _
    rw [matrixFunctor_map_tmul, matrixFunctor_map_tmul]
    change (matrixTensorEquiv k W U).symm ((r • f.hom.hom x) ⊗ₜ[k] w) = _
    rw [← TensorProduct.smul_tmul', map_smul]

namespace MatrixMorita

variable {k W} (e : W) (φ : W →ₗ[k] k)

/-- Contract the defining factor against a covector. -/
def contract (U : FGModuleCat.{u} k) : U ⊗[k] W →ₗ[k] U :=
  (TensorProduct.rid k U).toLinearMap ∘ₗ φ.lTensor U

omit [FiniteDimensional k W] in
theorem contract_tmul (x : U) (w : W) : contract φ U (x ⊗ₜ[k] w) = φ w • x := rfl

omit [FiniteDimensional k W] in
theorem rank_one (z : U ⊗[k] W) (w : W) :
    (φ.smulRight w).lTensor U z = contract φ U z ⊗ₜ[k] w := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, LinearMap.smulRight_apply, contract_tmul,
      TensorProduct.smul_tmul]
  | add x y hx hy => rw [map_add, map_add, TensorProduct.add_tmul, hx, hy]

/-- Recover a linear map on the multiplicity spaces by inserting `e`
and contracting with `φ`. -/
def recover (f : (matrixFunctor k W).obj V ⟶ (matrixFunctor k W).obj U) : V ⟶ U :=
  FGModuleCat.ofHom (V := V) (W := U)
    (contract φ U ∘ₗ (matrixTensorEquiv k W U).toLinearMap ∘ₗ f.hom.hom ∘ₗ
      (matrixTensorEquiv k W V).symm.toLinearMap ∘ₗ (TensorProduct.mk k V W).flip e)

theorem recover_apply (f : (matrixFunctor k W).obj V ⟶ (matrixFunctor k W).obj U) (x : V) :
    (recover e φ f).hom.hom x =
      contract φ U (matrixTensorEquiv k W U
        (f.hom.hom ((matrixTensorEquiv k W V).symm (x ⊗ₜ[k] e)))) := rfl

/-- Intertwining rank-one endomorphisms forces the map to act on the
multiplicity space alone. -/
def fullyFaithful (he : φ e = 1) : (matrixFunctor k W).FullyFaithful where
  preimage f := recover e φ f
  map_preimage {V U} f := by
    apply matrixFunctor_hom_ext
    intro x w
    have comm := f.comm (φ.smulRight w) ((matrixTensorEquiv k W V).symm (x ⊗ₜ[k] e))
    rw [matrixFunctor_ρ_tmul, LinearMap.smulRight_apply, he, one_smul] at comm
    apply (matrixTensorEquiv k W U).injective
    rw [matrixFunctor_map_tmul, LinearEquiv.apply_symm_apply, recover_apply, comm,
      matrixFunctor_ρ, rank_one]
  preimage_map {V U} f := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [recover_apply, matrixFunctor_map_tmul, LinearEquiv.apply_symm_apply,
      contract_tmul, he, one_smul]

/-- The isomorphism exhibiting essential surjectivity. -/
def multiplicityIso (he : φ e = 1) (X : FiniteModuleRep k (Module.End k W)) :
    (matrixFunctor k W).obj (FGModuleCat.of k (multiplicity X e φ)) ≅ X := by
  let V := FGModuleCat.of k (multiplicity X e φ)
  let a := matrixTensorEquiv k W V
  let b := multiplicityEquiv X e φ he
  refine isoMk (a.trans b).toModuleIso ?_
  intro t z
  change assemble X e φ (a (((matrixFunctor k W).obj V).ρ t z)) =
    X.ρ t (assemble X e φ (a z))
  rw [show a (((matrixFunctor k W).obj V).ρ t z) = t.lTensor V (a z) from matrixFunctor_ρ k W V t z]
  exact assemble_intertwines X e φ t (a z)

end MatrixMorita

variable [Nontrivial W]

/-- For nonzero finite-dimensional `W`, tensoring with `W` is an equivalence
from finite-dimensional vector spaces to representations of `End(W)`. -/
instance matrixFunctor_isEquivalence : (matrixFunctor k W).IsEquivalence := by
  obtain ⟨e, ne⟩ := exists_ne (0 : W)
  obtain ⟨φ, he⟩ := Module.Projective.exists_dual_eq_one k ne
  let ff := MatrixMorita.fullyFaithful e φ he
  exact { faithful := ff.faithful, full := ff.full
          essSurj := ⟨fun X => ⟨_, ⟨MatrixMorita.multiplicityIso e φ he X⟩⟩⟩ }

/-- The finite-dimensional matrix Morita equivalence with its specified
forward functor. -/
def matrixEquivalence : FGModuleCat.{u} k ≌ FiniteModuleRep k (Module.End k W) :=
  (matrixFunctor k W).asEquivalence

end CatLib.FiniteModuleRep
