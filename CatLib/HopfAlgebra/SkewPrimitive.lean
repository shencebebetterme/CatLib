/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:56:36 +08:00
-/
module

public import CatLib.HopfAlgebra.Coalgebra
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Skew primitives and extensions of one-dimensional comodules (EGNO 1.9.12)

For grouplikes `g, h`, we consider exact sequences `0 → g → V → h → 0` of
right comodules. A lift of `1` in the quotient determines a basis and hence
a coefficient in `Prim(g,h)`. Changing the lift changes this coefficient
by a multiple of `g - h`. The signs and the order of the grouplikes are
those of the right coaction convention in EGNO.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Coalgebra (IsSkewPrimitiveElem skewPrimitive)
open TensorProduct

universe u
variable {k : Type u} [Field k] {A : Type*} [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- A short exact sequence of right comodules with fixed one-dimensional ends.
The last two fields say that the inclusion and projection are comodule maps.
The middle term is automatically two-dimensional, as shown by `coordinates`. -/
structure GrouplikeExtension (g h : GroupLike k A) where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module k V]
  ρ : RightCoaction k A V
  i : k →ₗ[k] V
  p : V →ₗ[k] k
  inj : Function.Injective i
  exact : Function.Exact i p
  surj : Function.Surjective p
  coact_i : ∀ a, ρ.coact (i a) = i a ⊗ₜ[k] g.val
  coact_p : ∀ w, p.rTensor A (ρ.coact w) = p w ⊗ₜ[k] h.val

attribute [instance] GrouplikeExtension.add GrouplikeExtension.mod

namespace GrouplikeExtension

variable {g h : GroupLike k A} (E : GrouplikeExtension g h)

@[simp] theorem p_i (a : k) : E.p (E.i a) = 0 := (E.exact _).mpr ⟨a, rfl⟩

/-- Coordinates relative to the image of `1` and a chosen lift `v` of `1`. -/
def coordinates (v : E.V) (hv : E.p v = 1) : E.V ≃ₗ[k] k × k :=
  (E.exact.splitSurjectiveEquiv E.inj
    ⟨(LinearMap.id : k →ₗ[k] k).smulRight v, by ext; simp [hv]⟩).1

theorem coordinates_symm_apply (v : E.V) (hv : E.p v = 1) (z : k × k) :
    (E.coordinates v hv).symm z = E.i z.1 + z.2 • v := rfl

@[simp] theorem coordinates_i (v : E.V) (hv : E.p v = 1) (a : k) :
    E.coordinates v hv (E.i a) = (a, 0) := by
  apply (E.coordinates v hv).symm.injective
  simp [coordinates_symm_apply]

@[simp] theorem coordinates_lift (v : E.V) (hv : E.p v = 1) :
    E.coordinates v hv v = (0, 1) := by
  apply (E.coordinates v hv).symm.injective
  simp [coordinates_symm_apply]

@[simp] theorem coordinates_snd (v : E.V) (hv : E.p v = 1) (w : E.V) :
    (E.coordinates v hv w).2 = E.p w := by
  obtain ⟨z, rfl⟩ := (E.coordinates v hv).symm.surjective w
  rw [LinearEquiv.apply_symm_apply, coordinates_symm_apply]
  simp [hv]

/-- The first coordinate in the adapted basis. -/
def first (v : E.V) (hv : E.p v = 1) : E.V →ₗ[k] k :=
  (LinearMap.fst k k k) ∘ₗ (E.coordinates v hv).toLinearMap

private theorem decompose (v : E.V) (hv : E.p v = 1) (w : E.V) :
    E.first v hv w • E.i 1 + E.p w • v = w := by
  have eq := E.coordinates_symm_apply v hv (E.coordinates v hv w)
  rw [LinearEquiv.symm_apply_apply, coordinates_snd] at eq
  rw [← E.i.map_smul, smul_eq_mul, mul_one]
  exact eq.symm

private theorem tensor_decompose (v : E.V) (hv : E.p v = 1) (t : E.V ⊗[k] A) :
    E.i 1 ⊗ₜ[k] (TensorProduct.lid k A ((E.first v hv).rTensor A t)) +
      v ⊗ₜ[k] (TensorProduct.lid k A (E.p.rTensor A t)) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul w a =>
    simp only [LinearMap.rTensor_tmul, lid_tmul, ← smul_tmul, ← add_tmul, decompose]
  | add t u ht hu => simp only [map_add, tmul_add]; rw [add_add_add_comm, ht, hu]

/-- The upper-right coefficient of the coaction matrix in the adapted basis. -/
def coefficient (v : E.V) (hv : E.p v = 1) : A :=
  TensorProduct.lid k A ((E.first v hv).rTensor A (E.ρ.coact v))

theorem coact_lift (v : E.V) (hv : E.p v = 1) :
    E.ρ.coact v = E.i 1 ⊗ₜ[k] E.coefficient v hv + v ⊗ₜ[k] h.val := by
  simpa [coefficient, E.coact_p, hv] using (E.tensor_decompose v hv (E.ρ.coact v)).symm

theorem coefficient_eq_of_coact (v : E.V) (hv : E.p v = 1) {x : A}
    (eq : E.ρ.coact v = E.i 1 ⊗ₜ[k] x + v ⊗ₜ[k] h.val) : E.coefficient v hv = x := by
  simp [coefficient, eq, first]

/-- Coassociativity of the short exact sequence forces precisely the
`(g,h)`-skew-primitive identity. -/
theorem isSkewPrimitive_coefficient (v : E.V) (hv : E.p v = 1) :
    IsSkewPrimitiveElem k g.val h.val (E.coefficient v hv) := by
  apply Coalgebra.IsSkewPrimitiveElem.of_comul_eq_tmul_add_tmul g.isGroupLikeElem_val.counit_eq_one
    h.isGroupLikeElem_val.counit_eq_one
  have eq := LinearMap.congr_fun E.ρ.coassoc v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, E.coact_lift v hv, map_add,
    LinearMap.rTensor_tmul, E.coact_i, add_tmul, assoc_tmul, LinearMap.lTensor_tmul] at eq
  let π := (TensorProduct.lid k (A ⊗[k] A)).toLinearMap ∘ₗ (E.first v hv).rTensor (A ⊗[k] A)
  simpa [π, first] using congrArg π eq.symm

/-- Changing the lift by `c` times the first basis vector adds `c • (g - h)`. -/
theorem coefficient_change (v : E.V) (hv : E.p v = 1) (c : k) :
    E.coefficient (v + E.i c) (by simp [hv]) =
      E.coefficient v hv + c • (g.val - h.val) := by
  apply E.coefficient_eq_of_coact
  have eq : E.i c = c • E.i 1 := by rw [← E.i.map_smul, smul_eq_mul, mul_one]
  rw [map_add, E.coact_lift v hv, E.coact_i, eq, add_tmul, smul_tmul, smul_tmul,
    tmul_add, smul_sub, tmul_sub]
  abel

private theorem plane_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f t : k × k →ₗ[k] M} (h₀ : f (1, 0) = t (1, 0)) (h₁ : f (0, 1) = t (0, 1)) :
    f = t := by
  apply LinearMap.ext
  rintro ⟨a,b⟩
  have e : (a,b) = a • ((1, 0) : k × k) + b • ((0, 1) : k × k) := by ext <;> simp
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h₀, h₁]

/-- The upper triangular coaction matrix in the standard basis. -/
def matrix (x : skewPrimitive k g.val h.val) :
    k × k →ₗ[k] (k × k) ⊗[k] A :=
  (LinearMap.fst k k k).smulRight (((1, 0) : k × k) ⊗ₜ[k] g.val) +
    (LinearMap.snd k k k).smulRight
      (((1, 0) : k × k) ⊗ₜ[k] x.val + ((0, 1) : k × k) ⊗ₜ[k] h.val)

@[simp] private theorem matrix₀ (x : skewPrimitive k g.val h.val) :
    matrix x (1, 0) = ((1, 0) : k × k) ⊗ₜ[k] g.val := by simp [matrix]

@[simp] private theorem matrix₁ (x : skewPrimitive k g.val h.val) :
    matrix x (0, 1) = ((1, 0) : k × k) ⊗ₜ[k] x.val + ((0, 1) : k × k) ⊗ₜ[k] h.val := by
  simp [matrix]

/-- Conversely, each skew primitive gives the prescribed two-dimensional
right coaction. Coassociativity is checked on the two basis vectors. -/
def coaction (x : skewPrimitive k g.val h.val) : RightCoaction k A (k × k) where
  coact := matrix x
  coassoc := by
    apply plane_ext
    · simp [g.isGroupLikeElem_val.comul_eq_tmul_self]
    · simp [add_tmul, tmul_add, x.property.comul_eq_tmul_add_tmul,
        h.isGroupLikeElem_val.comul_eq_tmul_self, add_assoc]
  counit := by
    apply plane_ext
    · simp [g.isGroupLikeElem_val.counit_eq_one]
    · simp [x.property.counit_eq_zero, h.isGroupLikeElem_val.counit_eq_one]

/-- The standard representative of a skew primitive, with the first axis
as subcomodule and projection onto the second coordinate as quotient. -/
def ofSkewPrimitive (x : skewPrimitive k g.val h.val) : GrouplikeExtension g h where
  V := k × k
  ρ := coaction x
  i := LinearMap.inl k k k
  p := LinearMap.snd k k k
  inj := LinearMap.inl_injective
  exact := Function.Exact.inl_snd
  surj := Prod.snd_surjective
  coact_i a := by
    change matrix x (a, 0) = (a, 0) ⊗ₜ[k] g.val
    have eq : (a, 0) = a • ((1, 0) : k × k) := by ext <;> simp
    rw [eq, map_smul, matrix₀, smul_tmul']
  coact_p w := by
    change (LinearMap.snd k k k).rTensor A (matrix x w) = w.2 ⊗ₜ[k] h.val
    simp [matrix, smul_tmul']

end GrouplikeExtension
end CatLib
