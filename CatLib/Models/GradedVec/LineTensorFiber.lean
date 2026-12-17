/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:05:43 +08:00
-/
module

public import CatLib.Models.GradedVec.TensorLineVectors

/-! # Fibres of tensor products with homogeneous lines

For a group grading, tensoring with k_x translates each fibre isomorphically.
The two isomorphisms insert the canonical vector 1_x on the indicated side.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct DirectSum
universe u
variable {k G : Type u} [Field k] [Group G]
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "L" => line k

/-- The inclusion of a single summand V_a ⊗ W_b in the convolution fibre (V ⊗ W)_g is injective. -/
theorem convolutionι_injective (V W : Discrete G ⥤ ModuleCat.{u} k) {a b g : G} (p : a*b=g) :
    Function.Injective (convolutionι V W a b g p) := by
  let J := {s : G × G // s.1*s.2=g}
  let F (i : J) := V.obj ⟨i.val.1⟩ ⊗ W.obj ⟨i.val.2⟩
  let i : J := ⟨(a,b),p⟩
  let e := (ModuleCat.coprodIsoDirectSum F).toLinearEquiv.symm
  have inc (t : F i) : e (DirectSum.of (fun j => ↑(F j)) i t) = convolutionι V W a b g p t :=
    congr($(ModuleCat.lof_coprodIsoDirectSum_inv F i) t)
  intro v w eq
  exact DirectSum.of_injective i (e.injective ((inc v).trans (eq.trans (inc w).symm)))

variable (V : Discrete G ⥤ ModuleCat.{u} k)

/-- Inserting 1_x on the left identifies V_b with (k_x ⊗ V)_g when xb = g. -/
def lineLeftFiber {x b g : G} (p : x*b=g) : V.obj ⟨b⟩ ≃ₗ[k] ((L x).obj ⊗ V).obj ⟨g⟩ := by
  let f : V.obj ⟨b⟩ →ₗ[k] ((L x).obj ⊗ V).obj ⟨g⟩ := {
    toFun v := pureTensor (L x).obj V p (lineVector x) v
    map_add' := fun _ _ => pureTensor_add_right ..
    map_smul' := fun _ _ => pureTensor_smul_right .. }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro v w eq
    have q := convolutionι_injective (L x).obj V p eq
    let π := (TensorProduct.lid k (V.obj ⟨b⟩)).toLinearMap.comp ((lineSelf k x).hom.hom.rTensor (V.obj ⟨b⟩))
    simpa [π,lineVector] using congrArg π q
  · intro v
    change v ∈ LinearMap.range f
    induction v using convolution_induction (L x).obj V g with
    | zero => exact Submodule.zero_mem _
    | add u w hu hw => exact Submodule.add_mem _ hu hw
    | pure i j t u w =>
      by_cases hi : x = i
      · subst i
        obtain rfl : j = b := mul_left_cancel (t.trans p.symm)
        obtain ⟨s,rfl⟩ := exists_smul_lineVector x u
        exact ⟨s • w, by simp [f]⟩
      · simp [@Subsingleton.elim _ (line_off k hi) u 0]

@[simp] theorem lineLeftFiber_apply {x b g : G} (p : x*b=g) (v : V.obj ⟨b⟩) :
    lineLeftFiber V p v = pureTensor (L x).obj V p (lineVector x) v := rfl

/-- Inserting 1_x on the right identifies V_a with (V ⊗ k_x)_g when ax = g. -/
def lineRightFiber {a x g : G} (p : a*x=g) : V.obj ⟨a⟩ ≃ₗ[k] (V ⊗ (L x).obj).obj ⟨g⟩ := by
  let f : V.obj ⟨a⟩ →ₗ[k] (V ⊗ (L x).obj).obj ⟨g⟩ := {
    toFun v := pureTensor V (L x).obj p v (lineVector x)
    map_add' := fun _ _ => pureTensor_add_left ..
    map_smul' := fun _ _ => pureTensor_smul_left .. }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro v w eq
    have q := convolutionι_injective V (L x).obj p eq
    let π := (TensorProduct.rid k (V.obj ⟨a⟩)).toLinearMap.comp ((lineSelf k x).hom.hom.lTensor (V.obj ⟨a⟩))
    simpa [π,lineVector] using congrArg π q
  · intro v
    change v ∈ LinearMap.range f
    induction v using convolution_induction V (L x).obj g with
    | zero => exact Submodule.zero_mem _
    | add u w hu hw => exact Submodule.add_mem _ hu hw
    | pure i j t v w =>
      by_cases hj : x = j
      · subst j
        obtain rfl : i = a := mul_right_cancel (t.trans p.symm)
        obtain ⟨s,rfl⟩ := exists_smul_lineVector x w
        exact ⟨s • v, by simp [f]⟩
      · simp [@Subsingleton.elim _ (line_off k hj) w 0]

@[simp] theorem lineRightFiber_apply {a x g : G} (p : a*x=g) (v : V.obj ⟨a⟩) :
    lineRightFiber V p v = pureTensor V (L x).obj p v (lineVector x) := rfl

end CatLib.GradedVec
