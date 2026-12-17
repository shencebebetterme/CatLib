/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:24:27 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.PresentationFree
public import Mathlib.RingTheory.Bialgebra.Hom

/-! # The free product of two bialgebras

The coproduct and counit extend from those on the two factors as algebra maps.
Their identities are identities of algebra maps, so it suffices to check each
one on the factors. No commutation between the two inclusions is imposed.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrderedPresentation

open Coalgebra Bialgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k A B : Type u) [CommRing k] [Ring A] [Bialgebra k A] [Ring B] [Bialgebra k B]
local notation "U" => free k A B
local notation "i₁" => inl k A B
local notation "i₂" => inr k A B

/-- Extend the coproducts along the squares of the inclusions. -/
def freeComul : U →ₐ[k] U ⊗[k] U :=
  freeLift ((Algebra.TensorProduct.map i₁ i₁).comp (comulAlgHom k A))
    ((Algebra.TensorProduct.map i₂ i₂).comp (comulAlgHom k B))

/-- The common extension of the counits. -/
def freeCounit : U →ₐ[k] k := freeLift (counitAlgHom k A) (counitAlgHom k B)

theorem freeComul_inl (a : A) : freeComul k A B (i₁ a) =
    TensorProduct.map (i₁).toLinearMap (i₁).toLinearMap (comul (R := k) a) :=
  freeLift_inl _ _ a

theorem freeComul_inr (b : B) : freeComul k A B (i₂ b) =
    TensorProduct.map (i₂).toLinearMap (i₂).toLinearMap (comul (R := k) b) :=
  freeLift_inr _ _ b

theorem freeCounit_inl (a : A) :
    freeCounit k A B (i₁ a) = counit (R := k) a := freeLift_inl _ _ a

theorem freeCounit_inr (b : B) :
    freeCounit k A B (i₂ b) = counit (R := k) b := freeLift_inr _ _ b

section Factor

variable {D : Type u} [Ring D] [Bialgebra k D] (i : D →ₐ[k] free k A B)
    (hd : ∀ x : D, freeComul k A B (i x) =
      TensorProduct.map i.toLinearMap i.toLinearMap (comul (R := k) x))
    (hc : ∀ x : D, freeCounit k A B (i x) = counit (R := k) x)

include hd in
theorem coassoc_factor (x : D) :
    TensorProduct.assoc k U U U
      ((freeComul k A B).toLinearMap.rTensor U (freeComul k A B (i x))) =
      (freeComul k A B).toLinearMap.lTensor U (freeComul k A B (i x)) := by
  have e : (freeComul k A B).toLinearMap ∘ₗ i.toLinearMap =
      TensorProduct.map i.toLinearMap i.toLinearMap ∘ₗ comul (R := k) := LinearMap.ext hd
  rw [hd, LinearMap.rTensor_map, LinearMap.lTensor_map, e, ← LinearMap.map_rTensor,
    ← LinearMap.map_lTensor, ← TensorProduct.map_map_assoc, coassoc_apply]

include hd hc in
theorem counit_left_factor (x : D) :
    (freeCounit k A B).toLinearMap.rTensor U (freeComul k A B (i x)) =
      (1 : k) ⊗ₜ[k] i x := by
  have e : (freeCounit k A B).toLinearMap ∘ₗ i.toLinearMap = counit (R := k) :=
    LinearMap.ext hc
  rw [hd, LinearMap.rTensor_map, e]
  have h := congrArg (TensorProduct.map (LinearMap.id : k →ₗ[k] k) i.toLinearMap)
    (rTensor_counit_comul (R := k) x)
  rw [LinearMap.map_rTensor, LinearMap.id_comp, TensorProduct.map_tmul] at h
  exact h

include hd hc in
theorem counit_right_factor (x : D) :
    (freeCounit k A B).toLinearMap.lTensor U (freeComul k A B (i x)) =
      i x ⊗ₜ[k] (1 : k) := by
  have e : (freeCounit k A B).toLinearMap ∘ₗ i.toLinearMap = counit (R := k) :=
    LinearMap.ext hc
  rw [hd, LinearMap.lTensor_map, e]
  have h := congrArg (TensorProduct.map i.toLinearMap (LinearMap.id : k →ₗ[k] k))
    (lTensor_counit_comul (R := k) x)
  rw [LinearMap.map_lTensor, LinearMap.id_comp, TensorProduct.map_tmul] at h
  exact h

end Factor

/-- The free product is the coproduct of bialgebras. -/
instance freeBialgebra : Bialgebra k U := by
  refine Bialgebra.ofAlgHom (freeComul k A B) (freeCounit k A B) ?_ ?_ ?_
  · exact free_ext (coassoc_factor k A B i₁ (freeComul_inl k A B))
      (coassoc_factor k A B i₂ (freeComul_inr k A B))
  · exact free_ext
      (counit_left_factor k A B i₁ (freeComul_inl k A B) (freeCounit_inl k A B))
      (counit_left_factor k A B i₂ (freeComul_inr k A B) (freeCounit_inr k A B))
  · exact free_ext
      (counit_right_factor k A B i₁ (freeComul_inl k A B) (freeCounit_inl k A B))
      (counit_right_factor k A B i₂ (freeComul_inr k A B) (freeCounit_inr k A B))

@[simp] theorem comul_inl (a : A) : comul (R := k) (i₁ a) =
    TensorProduct.map (i₁).toLinearMap (i₁).toLinearMap (comul (R := k) a) :=
  freeComul_inl k A B a

@[simp] theorem comul_inr (b : B) : comul (R := k) (i₂ b) =
    TensorProduct.map (i₂).toLinearMap (i₂).toLinearMap (comul (R := k) b) :=
  freeComul_inr k A B b

@[simp] theorem counit_inl (a : A) : counit (R := k) (i₁ a) = counit (R := k) a :=
  freeCounit_inl k A B a

@[simp] theorem counit_inr (b : B) : counit (R := k) (i₂ b) = counit (R := k) b :=
  freeCounit_inr k A B b

/-- The left inclusion preserves both coalgebra operations. -/
def inlBialgHom : A →ₐc[k] U :=
  BialgHom.ofAlgHom i₁ (AlgHom.ext (counit_inl k A B))
    (AlgHom.ext fun a => (comul_inl k A B a).symm)

/-- The right inclusion preserves both coalgebra operations. -/
def inrBialgHom : B →ₐc[k] U :=
  BialgHom.ofAlgHom i₂ (AlgHom.ext (counit_inr k A B))
    (AlgHom.ext fun b => (comul_inr k A B b).symm)

@[simp] theorem inlBialgHom_apply (a : A) : inlBialgHom k A B a = i₁ a := rfl
@[simp] theorem inrBialgHom_apply (b : B) : inrBialgHom k A B b = i₂ b := rfl

variable {k A B} {E : Type v} [Semiring E] [Bialgebra k E]
    (f : A →ₐc[k] E) (g : B →ₐc[k] E)

/-- Any two bialgebra maps extend to a bialgebra map out of the free product. -/
def freeLiftBialgHom : U →ₐc[k] E := by
  let F := freeLift f.toAlgHom g.toAlgHom
  refine BialgHom.ofAlgHom F ?_ ?_
  · apply free_ext
    · intro a
      change counit (R := k) (freeLift f.toAlgHom g.toAlgHom (i₁ a)) = counit (R := k) (i₁ a)
      rw [freeLift_inl, counit_inl]
      exact CoalgHomClass.counit_comp_apply f a
    · intro b
      change counit (R := k) (freeLift f.toAlgHom g.toAlgHom (i₂ b)) = counit (R := k) (i₂ b)
      rw [freeLift_inr, counit_inr]
      exact CoalgHomClass.counit_comp_apply g b
  · apply free_ext
    · intro a
      change TensorProduct.map F.toLinearMap F.toLinearMap (comul (R := k) (i₁ a)) =
        comul (R := k) (freeLift f.toAlgHom g.toAlgHom (i₁ a))
      have e : F.toLinearMap ∘ₗ (i₁).toLinearMap = f.toLinearMap :=
        LinearMap.ext (freeLift_inl _ _)
      rw [comul_inl, TensorProduct.map_map, e, freeLift_inl]
      exact CoalgHomClass.map_comp_comul_apply f a
    · intro b
      change TensorProduct.map F.toLinearMap F.toLinearMap (comul (R := k) (i₂ b)) =
        comul (R := k) (freeLift f.toAlgHom g.toAlgHom (i₂ b))
      have e : F.toLinearMap ∘ₗ (i₂).toLinearMap = g.toLinearMap :=
        LinearMap.ext (freeLift_inr _ _)
      rw [comul_inr, TensorProduct.map_map, e, freeLift_inr]
      exact CoalgHomClass.map_comp_comul_apply g b

@[simp] theorem freeLiftBialgHom_toAlgHom :
    (freeLiftBialgHom f g).toAlgHom = freeLift f.toAlgHom g.toAlgHom := rfl

@[simp] theorem freeLiftBialgHom_apply (x : U) :
    freeLiftBialgHom f g x = freeLift f.toAlgHom g.toAlgHom x := rfl

end CatLib.OrderedPresentation
