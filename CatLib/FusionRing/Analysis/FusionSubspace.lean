/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:33:31 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FusionSubalgebra
public import CatLib.FusionRing.Analysis.FourierPair
public import CatLib.LinearAlgebra.FunctionBlocks

/-! # Restricting a fusion bialgebra to a subalgebra of functions

Definition 6.1 of Liu–Palcoux–Wu allows a subalgebra to have its
own pointwise unit. We only require the unit on the Fourier side,
closure under both multiplications, and the Fourier-side involution.
These conditions induce a canonical pair with the restricted traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open FunctionBlocks Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A} {S : Submodule ℂ (I → ℂ)}

/-- Closure conditions on the two sides. The inherited Fourier algebra
contains the ambient identity. The function algebra may have a smaller
identity and can identify different points. -/
structure IsFusionSubalgebra (P : FusionBialgebra I A) (S : Submodule ℂ (I → ℂ)) : Prop where
  mul : FunctionBlocks.Closed S
  unit : point P.unit ∈ S
  product : ∀ ⦃x y⦄, x ∈ S → y ∈ S → P.convolution x y ∈ S
  adjoint : ∀ ⦃x⦄, x ∈ S → P.adjoint x ∈ S

variable {s : Set I}

theorem FusionSupport.subalgebra (h : P.FusionSupport s) :
    P.IsFusionSubalgebra (LinearMap.range (extend s)) where
  mul := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨_,extend_mul f g⟩
  unit := ⟨_,extend_range (by rw [support_point]; exact Set.singleton_subset_iff.mpr h.unit)⟩
  product := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨_,extend_range (h.convolution (extend_support f) (extend_support g))⟩
  adjoint := by
    rintro _ ⟨f,rfl⟩
    exact ⟨_,extend_range (h.adjoint_mem (extend_support f))⟩

namespace IsFusionSubalgebra
variable (h : P.IsFusionSubalgebra S)
local notation "E" => decode h.mul
include h

theorem lift_star (f : Index S → ℂ) : E (star f) = star (E f) := by
  ext1 i
  by_cases a : eval S i = 0
  · rw [decode_zero h.mul _ a,Pi.star_apply,decode_zero h.mul _ a,star_zero]
  rw [decode_eval h.mul _ a,Pi.star_apply,Pi.star_apply,decode_eval h.mul _ a]

theorem lift_nonneg {f : Index S → ℂ} (hf : 0 ≤ f) : 0 ≤ E f := by
  intro i
  by_cases a : eval S i = 0
  · rw [decode_zero h.mul _ a]; exact le_rfl
  rw [decode_eval h.mul _ a]
  exact hf _

theorem star_mem {x : I → ℂ} (hx : x ∈ S) : star x ∈ S := by
  have a := decode_mem h.mul (star (encode S ⟨x,hx⟩))
  rwa [h.lift_star,decode_encode] at a

theorem unit_active : eval S P.unit ≠ 0 := by
  intro a
  have e := congrFun a ⟨point P.unit,h.unit⟩
  exact one_ne_zero ((point_self _).symm.trans e)

def identity : Index S := block S h.unit_active

theorem identity_iff (j : Index S) : j = h.identity ↔ rep S j = P.unit := by
  constructor
  · rintro rfl
    have e := congrFun (rep_eval S h.identity) ⟨point P.unit,h.unit⟩
    change point P.unit (rep S h.identity) = point P.unit P.unit at e
    simpa [point_apply] using e
  intro a
  exact Subtype.ext ((rep_eval S j).symm.trans (congrArg (eval S) a))

/-- The Fourier-side subalgebra with the usual identity and star. -/
def algebra : StarSubalgebra ℂ A where
  carrier := {y | P.fourier.symm y ∈ S}
  mul_mem' {x y} a b := by
    have k := h.product a b
    simpa only [Set.mem_ofPred_eq,convolution,LinearEquiv.apply_symm_apply] using k
  algebraMap_mem' c := by
    change P.fourier.symm _ ∈ S
    rw [Algebra.algebraMap_eq_smul_one,map_smul,← P.point_unit]
    exact S.smul_mem _ h.unit
  zero_mem' := by change P.fourier.symm 0 ∈ S; rw [map_zero]; exact S.zero_mem
  add_mem' {x y} a b := by change P.fourier.symm _ ∈ S; rw [map_add]; exact S.add_mem a b
  star_mem' {x} a := by
    have k := h.adjoint a
    simpa only [Set.mem_ofPred_eq,FusionBialgebra.adjoint,LinearEquiv.apply_symm_apply] using k

def transform : (Index S → ℂ) ≃ₗ[ℂ] h.algebra where
  toFun f := ⟨P.fourier (E f),by
    change P.fourier.symm _ ∈ S
    rw [LinearEquiv.symm_apply_apply]; exact decode_mem _ _⟩
  invFun x := encode S ⟨P.fourier.symm x.val,x.property⟩
  left_inv f := by
    ext1 j
    change P.fourier.symm (P.fourier (E f)) (rep S j) = _
    rw [LinearEquiv.symm_apply_apply,decode_rep]
  right_inv x := by
    apply Subtype.ext
    exact (congrArg P.fourier (decode_encode h.mul
      (⟨P.fourier.symm x.val,x.property⟩ : S))).trans (P.fourier.apply_symm_apply x.val)
  map_add' f g := Subtype.ext (by change P.fourier (E _) = _ + _; rw [map_add,map_add])
  map_smul' c f := Subtype.ext (by change P.fourier (E _) = c • _; rw [map_smul,map_smul])

theorem lift_inverse (x : h.algebra) :
    E (h.transform.symm x) = P.fourier.symm x.val :=
  decode_encode h.mul ⟨P.fourier.symm x.val,x.property⟩

theorem jones : h.transform.symm 1 = point h.identity := by
  ext1 i
  change P.fourier.symm 1 (rep S i) = _
  rw [← P.point_unit,point_apply,point_apply,h.identity_iff]

def pair : FourierPair (Index S) h.algebra where
  fourier := h.transform
  integral := P.integral.comp E
  trace := P.trace.comp h.algebra.toSubalgebra.val.toLinearMap
  integral_positive := by
    refine ⟨fun x y => congrArg _ (mul_comm x y),?_,?_⟩
    · intro f
      simp only [LinearMap.comp_apply,h.lift_star,P.integral_positive.2.1]
    · intro f n
      rw [LinearMap.comp_apply,decode_mul,h.lift_star]
      exact P.integral_positive.2.2 _ (fun e =>
        n (decode_injective h.mul (e.trans (map_zero _).symm)))
  trace_positive := ⟨fun x y => P.trace_positive.1 x.val y.val,
    fun x => P.trace_positive.2.1 x.val,fun x n =>
      P.trace_positive.2.2 x.val (fun e => n (Subtype.ext e))⟩
  plancherel f g := by
    rw [LinearMap.comp_apply P.integral,decode_mul,h.lift_star]
    exact P.plancherel _ _
  schur f g hf hg i := P.schur _ _ (h.lift_nonneg hf) (h.lift_nonneg hg) (rep S i)
  modular f g := by
    apply decode_injective h.mul
    rw [decode_mul,h.lift_inverse,h.lift_inverse,h.lift_inverse]
    change P.adjoint (E (f*g)) = P.adjoint (E f) * P.adjoint (E g)
    rw [decode_mul]
    exact P.toFourierPair.modular _ _
  unit := h.identity
  scale := 1
  scale_pos := one_pos
  jones := by rw [Complex.ofReal_one,one_smul,h.jones]

def restrict : FusionBialgebra (Index S) h.algebra where
  fourier := h.transform
  integral := P.integral.comp E
  trace := P.trace.comp h.algebra.toSubalgebra.val.toLinearMap
  integral_positive := h.pair.integral_positive
  trace_positive := h.pair.trace_positive
  plancherel := h.pair.plancherel
  schur := h.pair.schur
  dual := h.pair.dual
  dual_involutive := h.pair.partner_involutive
  conjugation := h.pair.conjugation
  unit := h.identity
  jones i := by rw [h.jones,point_apply]
  normalized := by
    rw [LinearMap.comp_apply,h.lift_inverse]
    exact P.normalized

theorem restrict_fourier (f : Index S → ℂ) :
    (h.restrict.fourier f).val = P.fourier (E f) := rfl

theorem restrict_convolution (f g : Index S → ℂ) :
    E (h.restrict.convolution f g) = P.convolution (E f) (E g) :=
  h.lift_inverse (h.transform f * h.transform g)

theorem range_decode : LinearMap.range (decode h.mul) = S := by
  ext x
  exact ⟨fun ⟨f,e⟩ => e ▸ decode_mem h.mul f,
    fun k => ⟨_,decode_encode h.mul ⟨x,k⟩⟩⟩

end IsFusionSubalgebra

/-- Conversely, the image of a map preserving the two algebra structures
satisfies all the closure conditions. -/
theorem IsFusionSubalgebra.of_embedding {J B : Type*} [Fintype J] [Ring B] [Algebra ℂ B]
    [StarRing B] [StarModule ℂ B] (Q : FusionBialgebra J B)
    (ι : (J → ℂ) →ₗ[ℂ] (I → ℂ)) (j : B →⋆ₐ[ℂ] A)
    (m : ∀ x y, ι (x*y) = ι x * ι y)
    (e : ∀ x, P.fourier (ι x) = j (Q.fourier x)) :
    P.IsFusionSubalgebra (LinearMap.range ι) where
  mul := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_,m x y⟩
  unit := by
    refine ⟨point Q.unit,P.fourier.injective ?_⟩
    rw [e,Q.point_unit,P.point_unit,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply,map_one]
  product := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    refine ⟨Q.convolution x y,P.fourier.injective ?_⟩
    rw [e,Q.fourier_convolution,map_mul,P.fourier_convolution,e,e]
  adjoint := by
    rintro _ ⟨x,rfl⟩
    refine ⟨Q.adjoint x,P.fourier.injective ?_⟩
    rw [e,Q.fourier_adjoint,map_star,P.fourier_adjoint,e]

end CatLib.FusionBialgebra
