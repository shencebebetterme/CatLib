/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:15:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralPresentation
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Integral tensors give the uniform trace estimate

The two-output operation in §5.3 is the inverse trace tensor multiplied
by a fixed scalar. In integral coordinates, every scaled dual row is in
the opposite unit ball. Testing a largest coordinate gives the uniform
trace defect required for the source norm.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Module
open scoped NNReal TensorProduct Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] (w : AbsoluteValue k ℝ≥0) (hw : IsNonarchimedean w)
    {V W U : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U] {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Multiplicative form of the minimum coordinate valuation. -/
def basisSize (b : Basis ι k V) (x : V) : ℝ≥0 :=
  Finset.univ.sup (fun i ↦ w (b.repr x i))

namespace basisSize
variable (b : Basis ι k V) (c : Basis κ k W) (d : Basis μ k U)

theorem coord (x : V) (i : ι) : w (b.repr x i) ≤ basisSize w b x :=
  Finset.le_sup (f := fun i ↦ w (b.repr x i)) (Finset.mem_univ i)

theorem pos (x : V) (hx : x ≠ 0) : 0 < basisSize w b x :=
  CoordinateExtension.norm_pos w _ b (fun _ ↦ rfl) x hx

theorem maximum (x : V) (hx : x ≠ 0) : ∃ i, basisSize w b x = w (b.repr x i) := by
  have he : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    apply hx
    rw [← b.sum_repr x, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ he (fun i ↦ w (b.repr x i))
  exact ⟨i, hi⟩

theorem smul (a : k) (x : V) : basisSize w b (a • x) = w a * basisSize w b x := by
  refine le_antisymm (CoordinateExtension.norm_smul w _ b (fun _ ↦ rfl) _ _) ?_
  by_cases hx : x = 0
  · rw [hx, smul_zero, show basisSize w b 0 = 0 from
      CoordinateExtension.norm_zero w _ b (fun _ ↦ rfl), mul_zero]
  obtain ⟨i, hi⟩ := maximum w b x hx
  have h := coord w b (a • x) i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, ← hi] at h
  exact h

include hw in
theorem bilinear (L : V →ₗ[k] W →ₗ[k] U)
    (h : ∀ i j, basisSize w d (L (b i) (c j)) ≤ 1) (x : V) (y : W) :
    basisSize w d (L x y) ≤ basisSize w b x * basisSize w c y := by
  conv_lhs => rw [← b.sum_repr x, ← c.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine CoordinateExtension.norm_sum_le w hw (basisSize w d) d (fun _ ↦ rfl) _ _ _ fun j ↦ ?_
  rw [Finset.smul_sum]
  refine CoordinateExtension.norm_sum_le w hw (basisSize w d) d (fun _ ↦ rfl) _ _ _ fun i ↦ ?_
  rw [smul, smul, ← mul_assoc, mul_comm (w (c.repr y j))]
  exact (mul_le_mul_right (h i j) _).trans (by
    rw [mul_one]
    exact mul_le_mul' (coord w b x i) (coord w c y j))

/-- An integral two-output tensor has integral rows, even for
rectangular spaces and unrelated choices of opposite bases. -/
theorem row (g : ι → W) (δ : k)
    (integral : basisSize w (b.tensorProduct c) (δ • ∑ i, b i ⊗ₜ[k] g i) ≤ 1) (i : ι) :
    basisSize w c (δ • g i) ≤ 1 := by
  apply Finset.sup_le
  intro j _
  have h := (coord w (b.tensorProduct c) (δ • ∑ i, b i ⊗ₜ[k] g i) (i,j)).trans integral
  simpa [Basis.tensorProduct_repr_tmul_apply, Finsupp.finsetSum_apply,
    Basis.repr_self, Finsupp.single_apply] using h

end basisSize

variable {D : Type*} [Category* D] [FusionCategory k D]
    (p : PivotalStructure D) {X Y : D}

/-- The inverse pairing viewed as a tensor with two outputs. -/
def inversePairing [IsAlgClosed k] (b : Basis ι k (X ⟶ Y)) :
    (X ⟶ Y) ⊗[k] (Y ⟶ X) :=
  ∑ i, b i ⊗ₜ[k] (BlockNorm.exists_trace_test p (b.coord i)).choose

variable [IsAlgClosed k]

theorem test_of_inversePairing (b : Basis ι k (X ⟶ Y)) (c : Basis κ k (Y ⟶ X))
    (δ : k) (hδ : δ ≠ 0)
    (integral : basisSize w (b.tensorProduct c) (δ • inversePairing p b) ≤ 1)
    (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, 0 < basisSize w c g ∧
      basisSize w b f * basisSize w c g ≤
        (w δ)⁻¹ * w (comparisonTrace k p.iso X (f ≫ g)) := by
  let u (i : ι) := (BlockNorm.exists_trace_test p (b.coord i)).choose
  obtain ⟨i, hi⟩ := basisSize.maximum w b f hf
  have pair : comparisonTrace k p.iso X (f ≫ u i) = b.repr f i :=
    (BlockNorm.exists_trace_test p (b.coord i)).choose_spec f
  have nz : u i ≠ 0 := by
    intro h
    rw [← pair, h, Limits.comp_zero, map_zero, map_zero] at hi
    exact (basisSize.pos w b f hf).ne' hi
  refine ⟨u i, basisSize.pos w c _ nz, ?_⟩
  have h := basisSize.row w b c u δ integral i
  rw [basisSize.smul] at h
  rw [pair, ← hi, mul_comm]
  exact mul_le_mul_left ((le_inv_mul_iff₀ (w.pos hδ)).mpr h |>.trans (mul_one _).le) _

/-- In lattice coordinates only entries on basis pairs must be checked.
The scalar δ is the squared global dimension of the original category
in the application to its center. -/
structure IntegralTensors (p : PivotalStructure D) (w : AbsoluteValue k ℝ≥0) (δ : k) where
  n : D → D → ℕ
  b : ∀ X Y, Basis (Fin (n X Y)) k (X ⟶ Y)
  identity : ∀ X, basisSize w (b X X) (𝟙 X) ≤ 1
  comp : ∀ X Y Z i j, basisSize w (b X Z) (b X Y i ≫ b Y Z j) ≤ 1
  tensor : ∀ X Y U V i j, basisSize w (b (X ⊗ U) (Y ⊗ V)) (b X Y i ⊗ₘ b U V j) ≤ 1
  inverse : ∀ X Y, basisSize w ((b X Y).tensorProduct (b Y X))
    (δ • inversePairing p (b X Y)) ≤ 1

namespace IntegralTensors
variable {p w} {δ : k}

variable (t : IntegralTensors p w δ) in

/-- No bound on the individual simple dimensions is needed here. -/
def sourceNorm (hw : IsNonarchimedean w) (hδ : δ ≠ 0) : SourceNorm p w where
  r := fun {X Y} ↦ basisSize w (t.b X Y)
  scalar := fun _ _ ↦ basisSize.smul w _ _ _
  id_le := t.identity
  comp_le := fun {X Y Z} ↦ basisSize.bilinear w hw (t.b X Y) (t.b Y Z) (t.b X Z)
    (Linear.comp (S := k) X Y Z) (t.comp X Y Z)
  tensor_le := fun {X Y U V} ↦ basisSize.bilinear w hw (t.b X Y) (t.b U V)
    (t.b (X ⊗ U) (Y ⊗ V)) (tensorHomLinear₂ k X Y U V) (t.tensor X Y U V)
  K := max 1 (w δ)⁻¹
  one_le := le_max_left _ _
  test := by
    intro X Y f hf
    obtain ⟨g, hg, h⟩ := test_of_inversePairing w p (t.b X Y) (t.b Y X) δ hδ (t.inverse X Y) f hf
    exact ⟨g, hg, h.trans (mul_le_mul_left (le_max_right _ _) _)⟩
  orth := fun X i ↦ ⟨_, t.b i.rep X, fun _ ↦ rfl⟩

end IntegralTensors
end CatLib.Frobenius
