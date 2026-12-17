/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:55:40 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.Algebra
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Multiplication of leading terms in a tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.SplitGrading
open TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (d : SplitGrading k V) (e : SplitGrading k W)

/-- To work through total degree n, split the degree budget between the two factors. -/
@[elab_as_elim]
theorem tensor_stage_induction {n : ℕ} {t : V ⊗[k] W} {motive : V ⊗[k] W → Prop}
    (ht : t ∈ (d.tensor e).stage n)
    (tmul : ∀ i j, i + j = n → ∀ x ∈ d.stage i, ∀ y ∈ e.stage j, motive (x ⊗ₜ[k] y))
    (zero : motive 0) (add : ∀ s t, motive s → motive t → motive (s + t))
    (smul : ∀ r : k, ∀ s, motive s → motive (r • s)) : motive t := by
  refine (d.tensor e).stage_induction (motive := motive) ht ?_ zero add
  intro m hm s hs
  change s ∈ d.tensorPart e m at hs
  induction hs using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, j, rfl, x, hx, y, hy, rfl⟩ := h
    exact tmul (n - j) j (by omega) x (d.le_stage (by omega) hx) y (e.le_stage le_rfl hy)
  | zero => exact zero
  | add _ _ _ _ a b => exact add _ _ a b
  | smul r s _ a => exact smul r s a

variable {A : Type*} [Ring A] [Algebra k A] (p : SplitGrading k A) [p.IsFilteredAlgebra]

theorem mul_mem_stage {i j} {x y : A} (hx : x ∈ p.stage i) (hy : y ∈ p.stage j) :
    x * y ∈ p.stage (i+j) := IsFilteredAlgebra.mul i j x hx y hy

theorem product_proj {i j} {x y : A} (hx : x ∈ p.stage i) (hy : y ∈ p.stage j) :
    p.product (p.proj i x ⊗ₜ[k] p.proj j y) = p.proj (i+j) (x*y) := by
  rw [← p.proj_tmul p hx hy]
  exact (p.tensor p).gr_proj p p.mul_filtered (p.tmul_mem_stage p hx hy)

/-- Tensor algebra multiplication for the graded ring, written in the split vector space. -/
def tensorProductMul : A ⊗[k] A →ₗ[k] A ⊗[k] A →ₗ[k] A ⊗[k] A :=
  LinearMap.mul k (p.Graded ⊗[k] p.Graded)

theorem tensorProductMul_tmul (x y z w : A) :
    p.tensorProductMul (x ⊗ₜ[k] y) (z ⊗ₜ[k] w) =
      p.product (x ⊗ₜ[k] z) ⊗ₜ[k] p.product (y ⊗ₜ[k] w) :=
  Algebra.TensorProduct.tmul_mul_tmul (R := k) (A := p.Graded) (B := p.Graded) x z y w

theorem tensorProductMul_proj {i j} {s t : A ⊗[k] A}
    (hs : s ∈ (p.tensor p).stage i) (ht : t ∈ (p.tensor p).stage j) :
    p.tensorProductMul ((p.tensor p).proj i s) ((p.tensor p).proj j t) =
      (p.tensor p).proj (i+j) (s*t) := by
  refine p.tensor_stage_induction p hs ?_ ?_ ?_ ?_
  · rintro a b rfl x hx y hy
    refine p.tensor_stage_induction p ht ?_ ?_ ?_ ?_
    · rintro c d rfl z hz w hw
      rw [proj_tmul _ _ hx hy, proj_tmul _ _ hz hw, p.tensorProductMul_tmul,
        p.product_proj hx hz, p.product_proj hy hw, Algebra.TensorProduct.tmul_mul_tmul,
        show a+b+(c+d) = a+c+(b+d) by omega,
        p.proj_tmul p (p.mul_mem_stage hx hz) (p.mul_mem_stage hy hw)]
    · simp
    · intro _ _ ha hb
      simp only [mul_add, map_add, ha, hb]
    · intro r u h
      simp only [mul_smul_comm, map_smul, h]
  · simp
  · intro _ _ ha hb
    simp only [add_mul, map_add, LinearMap.add_apply, ha, hb]
  · intro r u h
    simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, h]

end CatLib.SplitGrading
