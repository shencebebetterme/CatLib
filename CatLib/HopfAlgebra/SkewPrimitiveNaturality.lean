/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:08:13 +08:00
-/
module

public import CatLib.HopfAlgebra.SkewPrimitiveBaer

/-! # Naturality of the skew-primitive classification

A coalgebra map acts on right comodules by composing the coaction with
`id ⊗ f`. It acts on skew primitives by applying `f`. These operations
commute with the linear equivalence of EGNO 1.9.12.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Coalgebra (skewPrimitive)
open TensorProduct

variable {k : Type*} [Field k] {A B : Type*} [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B] (f : A →ₗc[k] B)

namespace RightCoaction
variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : RightCoaction k A V)

private theorem assoc_map (t : V ⊗[k] A) :
    TensorProduct.assoc k V B B (((f.toLinearMap.lTensor V ∘ₗ ρ.coact).rTensor B)
      (f.toLinearMap.lTensor V t)) =
    (TensorProduct.map f.toLinearMap f.toLinearMap).lTensor V
      (TensorProduct.assoc k V A A (ρ.coact.rTensor A t)) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, ht, hu]
  | tmul v a =>
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
    generalize ρ.coact v = z
    induction z using TensorProduct.inductionOn with
    | tmul => simp
    | add x y hx hy => simp only [map_add, add_tmul, hx, hy]

/-- Corestriction of a right comodule along a coalgebra homomorphism. -/
def corestrict : RightCoaction k B V where
  coact := f.toLinearMap.lTensor V ∘ₗ ρ.coact
  coassoc := by
    apply LinearMap.ext
    intro v
    have eq := LinearMap.congr_fun ρ.coassoc v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at eq ⊢
    rw [assoc_map f ρ, eq]
    generalize ρ.coact v = t
    induction t using TensorProduct.inductionOn with
    | tmul => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  counit := by
    apply LinearMap.ext
    intro v
    rw [← ρ.counit]
    simp only [LinearMap.comp_apply]
    generalize ρ.coact v = t
    induction t using TensorProduct.inductionOn with
    | tmul => simp
    | add x y hx hy => simp only [map_add, hx, hy]

end RightCoaction

namespace GrouplikeExtension

/-- The image grouplike labels the corestricted one-dimensional comodule. -/
def mapGroupLike (g : GroupLike k A) : GroupLike k B :=
  ⟨f g.val, g.isGroupLikeElem_val.map f⟩

variable {g h : GroupLike k A} (E : GrouplikeExtension g h)

/-- Corestrict an extension, leaving both linear maps unchanged. -/
def corestrict : GrouplikeExtension (mapGroupLike f g) (mapGroupLike f h) where
  V := E.V
  ρ := E.ρ.corestrict f
  i := E.i
  p := E.p
  inj := E.inj
  exact := E.exact
  surj := E.surj
  coact_i a := by simp [RightCoaction.corestrict, E.coact_i, mapGroupLike]
  coact_p w := by
    change E.p.rTensor B (f.toLinearMap.lTensor E.V (E.ρ.coact w)) = E.p w ⊗ₜ[k] f h.val
    have comm (t : E.V ⊗[k] A) : E.p.rTensor B (f.toLinearMap.lTensor E.V t) =
        f.toLinearMap.lTensor k (E.p.rTensor A t) := by
      induction t using TensorProduct.inductionOn with
      | tmul => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [comm, E.coact_p, LinearMap.lTensor_tmul]
    rfl

/-- Corestriction applies the coalgebra map to the upper-right coefficient. -/
theorem coefficient_corestrict (v : E.V) (hv : E.p v = 1) :
    (E.corestrict f).coefficient v hv = f (E.coefficient v hv) := by
  apply (E.corestrict f).coefficient_eq_of_coact
  change f.toLinearMap.lTensor E.V (E.ρ.coact v) =
    E.i 1 ⊗ₜ[k] f (E.coefficient v hv) + v ⊗ₜ[k] f h.val
  rw [E.coact_lift v hv, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
  rfl

variable (g h)

/-- The linear map induced on skew primitives. -/
def mapSkewPrimitive : skewPrimitive k g.val h.val →ₗ[k]
    skewPrimitive k (mapGroupLike f g).val (mapGroupLike f h).val :=
  (f.toLinearMap.comp (skewPrimitive k g.val h.val).subtype).codRestrict _
    (fun x => x.property.map f)

/-- The induced map on the quotient sends the trivial line into the trivial line. -/
def mapParameters : Parameters g h →ₗ[k] Parameters (mapGroupLike f g) (mapGroupLike f h) :=
  (trivialLine g h).mapQ _ (mapSkewPrimitive f g h) (by
    intro x hx
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (show x.val ∈ k ∙ (g.val - h.val) from hx)
    change f x.val ∈ k ∙ (f g.val - f h.val)
    rw [← hr, map_smul, map_sub]
    exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)

variable {g h}

/-- Naturality on arbitrary extension representatives. -/
theorem classOf_corestrict :
    (E.corestrict f).classOf = mapParameters f g h E.classOf := by
  obtain ⟨v, hv⟩ := E.surj 1
  rw [← (E.corestrict f).classAt_eq_classOf v hv, ← E.classAt_eq_classOf v hv]
  simp only [classAt, mapParameters, Submodule.mapQ_apply]
  exact congrArg (Submodule.Quotient.mk (p := trivialLine _ _))
    (Subtype.ext (E.coefficient_corestrict f v hv))

/-- The linear map on extension classes induced by corestriction. Its action
on representatives is verified by `mapYoneda_yonedaClass` below. -/
def mapYoneda (g h : GroupLike k A) :
    YonedaExt₁ h g →ₗ[k] YonedaExt₁ (mapGroupLike f h) (mapGroupLike f g) :=
  (skewPrimitiveEquiv (mapGroupLike f g) (mapGroupLike f h)).toLinearMap ∘ₗ
    mapParameters f g h ∘ₗ (skewPrimitiveEquiv g h).symm.toLinearMap

/-- This map sends every extension to the class of its corestriction. -/
theorem mapYoneda_yonedaClass :
    mapYoneda f g h E.yonedaClass = (E.corestrict f).yonedaClass := by
  simp only [mapYoneda, LinearMap.comp_apply, LinearEquiv.coe_coe,
    skewPrimitiveEquiv_symm_apply]
  rw [← classOf_corestrict, ← skewPrimitiveEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- Naturality of the linear classification of EGNO 1.9.12. -/
theorem skewPrimitiveEquiv_naturality (x : Parameters g h) :
    mapYoneda f g h (skewPrimitiveEquiv g h x) =
      skewPrimitiveEquiv (mapGroupLike f g) (mapGroupLike f h) (mapParameters f g h x) := by
  simp [mapYoneda]

/-- The same commutativity on an individual underlying short exact sequence. -/
theorem skewPrimitiveEquiv_corestrict :
    skewPrimitiveEquiv (mapGroupLike f g) (mapGroupLike f h)
      (mapParameters f g h E.classOf) = (E.corestrict f).yonedaClass := by
  rw [← classOf_corestrict, ← skewPrimitiveEquiv_symm_apply, LinearEquiv.apply_symm_apply]

end GrouplikeExtension
end CatLib
