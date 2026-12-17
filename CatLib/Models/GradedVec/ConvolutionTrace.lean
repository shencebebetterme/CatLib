/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:14:32 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Maps
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Traces on graded convolution

The projection to V_a ⊗ W_b splits the inclusion in degree g = ab.
Only the diagonal blocks of a graded endomorphism contribute to its trace.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
universe u
variable {G k : Type u} [Group G] [Field k] (V W : Discrete G ⥤ ModuleCat.{u} k)
  {a b c d g : G}

/-- Projection (V ⊗ W)_g → V_a ⊗ W_b to the summand indexed by ab = g. -/
def convolutionπ (p : a*b=g) :
    ((V ⊗ W).obj ⟨g⟩) →ₗ[k] (V.obj ⟨a⟩ ⊗[k] W.obj ⟨b⟩) :=
  (convolutionDesc V W (V := V.obj ⟨a⟩ ⊗ W.obj ⟨b⟩) fun i j _ =>
    if q : (i,j) = (a,b) then eqToHom (by cases Prod.mk.inj q; subst_vars; rfl) else 0).hom

theorem convolutionπ_pure (p : a*b=g) (v : V.obj ⟨a⟩) (w : W.obj ⟨b⟩) :
    convolutionπ V W p (pureTensor V W p v w) = v ⊗ₜ[k] w := by
  unfold convolutionπ
  exact (desc_pure V W _ p v w).trans (by simp)

theorem convolutionπ_pure_of_ne (p : a*b=g) (q : c*d=g) (ne : c ≠ a)
    (v : V.obj ⟨c⟩) (w : W.obj ⟨d⟩) :
    convolutionπ V W p (pureTensor V W q v w) = 0 := by
  unfold convolutionπ
  exact (desc_pure V W _ q v w).trans (by simp [ne])

variable [Fintype G]

/-- The projections and inclusions resolve the identity on each convolution fibre:
∑_a ι_{a,a⁻¹g} π_{a,a⁻¹g} = id. -/
theorem convolution_resolution (g : G) :
    ∑ a : G, (convolutionι V W a (a⁻¹*g) g (mul_inv_cancel_left a g)).hom.comp
      (convolutionπ V W (mul_inv_cancel_left a g)) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  induction z using convolution_induction V W g with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add]
  | pure a b p v w =>
    rw [LinearMap.sum_apply, Finset.sum_eq_single a]
    · have e : b = a⁻¹*g := by rw [← p, inv_mul_cancel_left]
      subst b
      rw [LinearMap.comp_apply,convolutionπ_pure]
      rfl
    · intro c _ ne
      rw [LinearMap.comp_apply,convolutionπ_pure_of_ne V W _ _ (Ne.symm ne),map_zero]
    · simp

/-- The (a,b)-diagonal block of f is π_{a,b} f ι_{a,b}. -/
def convolutionBlock (p : a*b=g) (f : Module.End k ((V ⊗ W).obj ⟨g⟩)) :
    Module.End k (V.obj ⟨a⟩ ⊗[k] W.obj ⟨b⟩) :=
  (convolutionπ V W p).comp (f.comp (convolutionι V W a b g p).hom)

/-- Compute tr(f_g) as the sum of the ordinary traces on the diagonal blocks ab = g. -/
theorem trace_convolution (g : G) [Module.Finite k ((V ⊗ W).obj ⟨g⟩)]
    [∀ a : G, Module.Finite k (V.obj ⟨a⟩)] [∀ b : G, Module.Finite k (W.obj ⟨b⟩)]
    (f : Module.End k ((V ⊗ W).obj ⟨g⟩)) :
    LinearMap.trace k _ f = ∑ a : G, LinearMap.trace k _
      (convolutionBlock V W (mul_inv_cancel_left a g) f) := by
  conv_lhs =>
    rw [← mul_one f]
    change LinearMap.trace k _ (f * (LinearMap.id : Module.End k ((V ⊗ W).obj ⟨g⟩)))
    rw [← convolution_resolution V W g, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact LinearMap.trace_comp_comm' (convolutionπ V W (mul_inv_cancel_left a g))
    (f.comp (convolutionι V W a (a⁻¹*g) g (mul_inv_cancel_left a g)).hom)

end CatLib.GradedVec
