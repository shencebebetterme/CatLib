/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:10:25 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FusionSupport

/-! # Restricting a fusion bialgebra to a coordinate ideal

Zero extension realizes the commutative algebra on the atoms of a
fusion-closed subset. Its Fourier image is a unital star subalgebra.
Both traces, convolution, the involution and the Jones atom restrict.
This supplies the subalgebra in Liu–Palcoux–Wu, Proposition 6.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {I A : Type*} {s : Set I}

/-- Zero extension identifies the smaller function algebra with the range
of multiplication by its indicator. -/
def extend (s : Set I) : (s → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun f i := if h : i ∈ s then f ⟨i,h⟩ else 0
  map_add' f g := by ext1 i; simp only [Pi.add_apply]; split <;> simp
  map_smul' c f := by ext1 i; simp only [Pi.smul_apply]; split <;> simp

theorem extend_apply (f : s → ℂ) (i : I) :
    extend s f i = if h : i ∈ s then f ⟨i,h⟩ else 0 := rfl

theorem extend_val (f : s → ℂ) (i : s) : extend s f i = f i := by
  rw [extend_apply,dite_eq_left i.property]

theorem extend_injective (s : Set I) : Function.Injective (extend s) := by
  intro f g e
  ext1 i
  rw [← extend_val f i,e,extend_val]

theorem extend_range {x : I → ℂ} (h : Function.support x ⊆ s) :
    extend s (fun i => x i) = x := by
  ext1 i
  rw [extend_apply]
  split
  · rfl
  · rename_i n
    exact (of_not_not (fun e => n (h (show i ∈ Function.support x from e)))).symm

theorem extend_support (f : s → ℂ) : Function.support (extend s f) ⊆ s := by
  intro i h
  by_contra e
  exact h (by rw [extend_apply,dite_eq_right e])

theorem extend_mul (f g : s → ℂ) : extend s (f*g) = extend s f * extend s g := by
  ext1 i
  simp only [Pi.mul_apply,extend_apply]
  split <;> simp

theorem extend_star (f : s → ℂ) : extend s (star f) = star (extend s f) := by
  ext1 i
  simp only [Pi.star_apply,extend_apply]
  split <;> simp

theorem extend_nonneg {f : s → ℂ} (h : 0 ≤ f) : 0 ≤ extend s f := by
  intro i
  rw [extend_apply]
  split
  · exact h _
  · exact le_rfl

theorem extend_one (s : Set I) : extend s 1 = indicator s := by
  ext1 i
  simp [extend_apply,indicator]

theorem extend_range_iff {x : I → ℂ} :
    (∃ f, extend s f = x) ↔ indicator s * x = x := by
  constructor
  · rintro ⟨f,rfl⟩
    rw [← extend_one,← extend_mul,one_mul]
  intro e
  refine ⟨_,extend_range ?_⟩
  intro i h
  by_contra n
  have t := congrFun e i
  simp only [Pi.mul_apply,indicator,ite_eq_right n,zero_mul] at t
  exact h t.symm

variable [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A}
namespace FusionSupport
variable (h : P.FusionSupport s)
include h

theorem adjoint_mem {x : I → ℂ} (hx : Function.support x ⊆ s) :
    Function.support (P.adjoint x) ⊆ s := by
  intro i n
  apply (h.dual_mem i).mp
  exact hx (fun e => n (by rw [P.adjoint_apply,e,star_zero]))

def algebra : StarSubalgebra ℂ A where
  carrier := {x | Function.support (P.fourier.symm x) ⊆ s}
  mul_mem' {x y} hx hy := by
    have m := h.convolution hx hy
    simpa only [Set.mem_ofPred_eq,FusionBialgebra.convolution,LinearEquiv.apply_symm_apply] using m
  algebraMap_mem' c := by
    intro i n
    by_contra e
    apply n
    rw [Algebra.algebraMap_eq_smul_one,map_smul,← P.point_unit,Pi.smul_apply,
      point_apply,ite_eq_right (show i ≠ P.unit from fun t => e (t.symm ▸ h.unit)),smul_zero]
  zero_mem' := by
    intro i n
    exact (n (by rw [map_zero]; rfl)).elim
  add_mem' {x y} hx hy := by
    intro i n
    by_contra e
    apply n
    have a : P.fourier.symm x i = 0 := of_not_not (fun t => e (hx t))
    have b : P.fourier.symm y i = 0 := of_not_not (fun t => e (hy t))
    rw [map_add,Pi.add_apply,a,b,zero_add]
  star_mem' {x} hx := by
    have a := h.adjoint_mem hx
    simpa only [Set.mem_ofPred_eq,FusionBialgebra.adjoint,LinearEquiv.apply_symm_apply] using a

def transform : (s → ℂ) ≃ₗ[ℂ] h.algebra where
  toFun f := ⟨P.fourier (extend s f),by
    change Function.support (P.fourier.symm _) ⊆ s
    rw [LinearEquiv.symm_apply_apply]
    exact extend_support _⟩
  invFun x i := P.fourier.symm x.val i
  left_inv f := by
    ext1 i
    simp only [LinearEquiv.symm_apply_apply,extend_val]
  right_inv x := by
    apply Subtype.ext
    exact (congrArg P.fourier (extend_range (x.property :
      Function.support (P.fourier.symm x.val) ⊆ s))).trans (P.fourier.apply_symm_apply x.val)
  map_add' f g := Subtype.ext (by change P.fourier (extend _ _) = _ + _; rw [map_add,map_add])
  map_smul' c f := Subtype.ext (by change P.fourier (extend _ _) = c • _; rw [map_smul,map_smul])

def dualPerm : Equiv.Perm s where
  toFun i := ⟨P.dual i,h.dual i.property⟩
  invFun i := ⟨P.dual i,h.dual i.property⟩
  left_inv i := Subtype.ext (P.dual_involutive i)
  right_inv i := Subtype.ext (P.dual_involutive i)

def restrict : FusionBialgebra s h.algebra where
  fourier := h.transform
  integral := P.integral.comp (extend s)
  trace := P.trace.comp h.algebra.toSubalgebra.val.toLinearMap
  integral_positive := by
    refine ⟨fun x y => congrArg _ (mul_comm x y),?_,?_⟩
    · intro x
      simp only [LinearMap.comp_apply,extend_star,P.integral_positive.2.1]
    · intro x n
      rw [LinearMap.comp_apply,extend_mul,extend_star]
      exact P.integral_positive.2.2 _ (fun e =>
        n (extend_injective s (e.trans (map_zero _).symm)))
  trace_positive := ⟨fun x y => P.trace_positive.1 x.val y.val,
    fun x => P.trace_positive.2.1 x.val,fun x n =>
      P.trace_positive.2.2 x.val (fun e => n (Subtype.ext e))⟩
  plancherel f g := by
    rw [LinearMap.comp_apply (P.integral),extend_mul,extend_star]
    exact P.plancherel _ _
  schur f g hf hg i := P.schur _ _ (extend_nonneg hf) (extend_nonneg hg) i
  dual := h.dualPerm
  dual_involutive i := Subtype.ext (P.dual_involutive i)
  conjugation f i := (P.conjugation (extend s f) i).trans (congrArg star (extend_val f (h.dualPerm i)))
  unit := ⟨P.unit,h.unit⟩
  jones i := by
    change P.fourier.symm 1 i = _
    simp [P.jones,Subtype.ext_iff]
  normalized := by
    change P.integral (extend s (fun i => P.fourier.symm 1 i)) = 1
    rw [extend_range (show Function.support (P.fourier.symm 1) ⊆ s from
      (1 : h.algebra).property),P.normalized]

theorem restrict_fourier (f : s → ℂ) :
    (h.restrict.fourier f).val = P.fourier (extend s f) := rfl

theorem restrict_convolution (f g : s → ℂ) :
    extend s (h.restrict.convolution f g) = P.convolution (extend s f) (extend s g) :=
  extend_range (h.convolution (extend_support f) (extend_support g))

theorem extend_injective_transform (x : h.algebra) :
    extend s (h.restrict.fourier.symm x) = P.fourier.symm x.val :=
  extend_range x.property

theorem indicator_biprojection :
    P.Biprojection (indicator s) ↔ h.restrict.weights.Multiplicative := by
  rw [h.restrict.multiplicative_iff_square]
  constructor
  · intro hb
    refine ⟨(P.size (indicator s) : ℂ),Subtype.ext ?_⟩
    change (h.restrict.fourier 1).val * (h.restrict.fourier 1).val =
      (P.size (indicator s) : ℂ) • (h.restrict.fourier 1).val
    rw [h.restrict_fourier,extend_one,← P.fourier_convolution,hb.convolution,map_smul]
  rintro ⟨c,e⟩
  have u := congrArg Subtype.val e
  change (h.restrict.fourier 1).val * (h.restrict.fourier 1).val =
    c • (h.restrict.fourier 1).val at u
  rw [h.restrict_fourier,extend_one,← P.fourier_convolution,← map_smul,
    EmbeddingLike.apply_eq_iff_eq] at u
  have t := P.adjoint_convolution_self (indicator_projection s)
  rw [h.adjoint,u,Pi.smul_apply,indicator_eq_one.mpr h.unit,smul_eq_mul,mul_one] at t
  exact biprojection_iff.mpr ⟨indicator_projection _,h.nonzero,h.adjoint,by rw [u,t]⟩

end FusionSupport

/-- Exact correspondence for arbitrary weights. The required normalization
is intrinsic to the restricted bialgebra, and need not hold on the ambient one. -/
def biprojectionRestriction (P : FusionBialgebra I A) :
    {b // P.Biprojection b} ≃
      {s : {s // P.FusionSupport s} // s.property.restrict.weights.Multiplicative} where
  toFun b := ⟨⟨_,b.property.support⟩,b.property.support.indicator_biprojection.mp
    (by change P.Biprojection (supportProj b.val); rw [supportProj_eq b.property.projection]
        exact b.property)⟩
  invFun s := ⟨_,s.val.property.indicator_biprojection.mpr s.property⟩
  left_inv b := Subtype.ext (supportProj_eq b.property.projection)
  right_inv s := Subtype.ext (Subtype.ext (support_indicator s.val.val))

end CatLib.FusionBialgebra
