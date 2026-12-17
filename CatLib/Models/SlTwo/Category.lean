/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:21:59 +08:00
-/
module

public import CatLib.Models.SlTwo.Recoupling
public import CatLib.FusionCategory.FusionChannels.Ribbon
public import CatLib.FusionCategory.FusionChannels.Modularity
public import CatLib.FusionCategory.FusionChannels.RecouplingTable
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.TensorCategory.Ribbon.Hierarchy

/-! # The modular category of affine sl₂ recoupling data

Given the local scalar identities in `RecouplingData k`, the tensor product
of graded spaces uses the level-`k` Clebsch–Gordan channels. The braiding,
duality, ribbon trace, and modularity are constructed here. In particular
the two signs `(-1)^a` in the vacuum entry and the exchange cancel, giving
the positive sine ratio as the trace of the identity on the weight-`a` line.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.SlTwo

/-- The Casimir phases `θ(a)` as units of `ℂ`. -/
def twistUnit (k : ℕ) (a : Weight k) : ℂˣ :=
  Units.mk0 (twist k a) (Complex.exp_ne_zero _)

theorem twist_self_dual (k : ℕ) (a b : Weight k) (h : (channels k).allows a b 0) :
    twistUnit k a = twistUnit k b := congrArg (twistUnit k) ((allows_vacuum k a b).mp h)

namespace RecouplingData
variable {k : ℕ} (D : RecouplingData k)

/-- Finite-dimensional `Weight k`-graded spaces with associator `D.F`. -/
abbrev Category := D.recoupling.Space

/-- On the `c`-channel of `a ⊗ b` the braiding exchanges vectors and multiplies by `Rᶜₐᵦ`. -/
instance braidedCategory : BraidedCategory D.Category :=
  D.recoupling.braided (channels_symmetric k) (crossing k) (crossing_ne_zero k)
    D.hexagon D.hexagon_reverse

/-- All homogeneous lines are self-dual, with cup normalized by `1 / Fᵃₐₐₐ[0,0]`. -/
instance rigidCategory : RigidCategory D.Category :=
  D.recoupling.rigid (fun a ↦ (allows_vacuum k a a).mpr rfl) D.vacuum_ne_zero

instance fusionCategory : FusionCategory ℂ D.Category := .ofExisting ℂ D.Category

/-- The simple object of weight `a`, supported only in degree `a`. -/
abbrev line (a : Weight k) : D.Category := GradedVec.line ℂ a

instance simple_line (a : Weight k) : Simple (D.line a) := GradedVec.simple_line ℂ a

/-- The weight alcove enumerates all simple isomorphism classes. -/
def labels : Weight k ≃ SimpleClass D.Category := GradedVec.simpleClassEquiv ℂ

/-- The actual space of intertwiners `V_c ⟶ V_a ⊗ V_b` has the truncated multiplicity. -/
theorem line_multiplicity (a b c : Weight k) :
    Module.finrank ℂ (D.line c ⟶ D.line a ⊗ D.line b) = fusion k a b c := by
  refine (lineTensor_multiplicity (k := ℂ) (channels k) a b c).trans ?_
  simp only [allows_iff]
  exact (fusion_eq_ite k a b c).symm

/-- The category's numbered Grothendieck table is the level-`k` table. -/
theorem categoryTable_eq : categoryTable ℂ D.labels = table k := by
  refine (recoupling_categoryTable D.recoupling (Equiv.refl (Weight k))).trans ?_
  funext a b c
  simp only [Equiv.refl_apply, allows_iff]
  exact (fusion_eq_ite k a b c).symm

/-- The categorical Frobenius–Perron dimension of label `a` is `[a+1]`. -/
theorem fpDim (a : Weight k) : fusionFPDim ℂ (D.labels a).rep = qdim k a := by
  rw [← categoryTable_fpDim ℂ D.labels a, D.categoryTable_eq, fpDim_eq]

/-- The global Frobenius–Perron dimension is `(k+2) / (2 sin²(π/(k+2)))`. -/
theorem globalFPDim : fusionGlobalFPDim (C := D.Category) ℂ =
    ((k : ℝ) + 2) / (2 * Real.sin (Real.pi / ((k : ℝ) + 2)) ^ 2) := by
  rw [← categoryTable_globalFPDim ℂ D.labels, D.categoryTable_eq, globalFPDim_eq]

theorem braiding_hom (X Y : D.Category) :
    (β_ X Y).hom = (channels k).crossingHom (crossing k) X Y := rfl

/-- The ribbon structure acts by the Casimir twist on each homogeneous summand. -/
def ribbon : RibbonStructure D.Category :=
  D.recoupling.ribbon (crossing k) (twistUnit k) D.braiding_hom (channels_symmetric k)
    (crossing_balancing k) (twist_self_dual k)

/-- The twist on `V_a` is the scalar `exp(π i a(a+2) / (2(k+2)))`. -/
theorem twist_line (a : Weight k) :
    D.ribbon.θ.hom.app (D.line a) = twist k a • 𝟙 (D.line a) := by
  apply FusionChannels.from_line_ext
  rfl

/-- Closing the identity on `V_a` gives `d(a) = sin((a+1)π/(k+2)) / sin(π/(k+2))`. -/
theorem trace_line (a : Weight k) :
    (D.ribbon.trace (𝟙 (D.line a))).asHom = (qdim k a : ℂ) • 𝟙 (𝟙_ D.Category) := by
  refine (D.recoupling.ribbon_trace_line (crossing k) (twistUnit k) D.braiding_hom
    (channels_symmetric k) (crossing_balancing k) (twist_self_dual k) a
    ((allows_vacuum k a a).mpr rfl) (D.vacuum_ne_zero a)).trans ?_
  change ((D.F a a a a 0 0)⁻¹ * twist k a * crossing k a a 0) • 𝟙 (𝟙_ D.Category) = _
  rw [mul_assoc, twist_mul_crossing_vacuum, ← D.vacuum a, mul_comm (qdim k a : ℂ),
    inv_mul_cancel_left₀ (D.vacuum_ne_zero a)]

/-- The ribbon traces of double crossings give the sine matrix with `S₀₀ = 1`. -/
theorem sMatrix_eq : (D.ribbon.sMatrix ℂ).submatrix D.labels D.labels = complexS k :=
  D.recoupling.sMatrix_eq_of_line_traces D.ribbon (crossing k) (channels_symmetric k)
    D.braiding_hom (crossing_zero k) (fun a ↦ qdim k a) D.trace_line
    (complexS k) (sMatrix_eq_crossing_sum k)

/-- Nonsingularity follows from sine orthogonality after computing the ribbon traces. -/
theorem modular : D.ribbon.IsModular ℂ :=
  D.recoupling.isModular_of_line_traces D.ribbon (crossing k) (channels_symmetric k)
    D.braiding_hom (crossing_zero k) (fun a ↦ qdim k a) D.trace_line
    (complexS k) (sMatrix_eq_crossing_sum k) (complexS_det_ne_zero k)

/-- The modular tensor structure uses the fusion tensor product, exchange phases and
Casimir twist constructed above. -/
instance modularFusionCategory : ModularFusionCategory ℂ D.Category := by
  letI : BraidedFusionCategory ℂ D.Category := .ofExisting ℂ D.Category
  letI : PremodularCategory ℂ D.Category := .ofRibbon ℂ D.ribbon
  exact .ofModular ℂ D.modular

end RecouplingData
end CatLib.SlTwo
