/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:45:14 +08:00
-/
module

public import CatLib.Modular.VerlindeOver
public import CatLib.TensorCategory.Ribbon.ClosedCrossing
public import CatLib.TensorCategory.Ribbon.ChannelRecognition

/-! # Recognizing labelled ribbon matrices from fusion spaces

Given a braided fusion category and a numbering, an assignment of simple
twist units must have the prescribed monodromy on each whole fusion space.
The value of the closed crossing then fixes the dimension of each label.
Balancing determines all remaining entries of the Hopf-link matrix.
These tests use no prior choice of ribbon or pivotal structure.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {k I : Type*} [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (e : I ≃ SimpleClass C)
    (u : I) (S : Matrix I I k) (τ : I → kˣ)

/-- Conditions on the proposed eigenvalues and the given braided category.
The twist units are the inverses of the diagonal entries in CatLib's
modular datum convention. The matrix is unnormalized. -/
structure RibbonMatrixConditions [Fintype I] : Prop where
  /-- The chosen vacuum is the tensor unit. -/
  unit : e u = fusionUnitClass k
  /-- The proposed eigenvalues are compatible with duality and monodromy. -/
  channels : RibbonStructure.ChannelConditions (τ ∘ e.symm)
  /-- Closed crossings give the proposed dimensions. -/
  dimensions : ∀ i, (τ i : k) • crossingClosure (e i).rep ((e i).repᘁ) =
    S u i • 𝟙 (𝟙_ C)
  /-- Balancing gives the remaining matrix entries. -/
  balancing : ∀ i j, (τ i : k) * (τ j : k) * S i j =
    ∑ l, (fusionMultiplicity k (e i).rep (e j).rep (e l).rep : k) * (τ l : k) * S u l

namespace FusionCenter

variable [IsAlgClosed k] (r : RibbonStructure C)

/-- Closed crossings determine the dimensions once the twist is known. -/
theorem twist_closure_iff {i : SimpleClass C} {d : k} :
    twistScalar k r i • crossingClosure i.rep (i.repᘁ) = d • 𝟙 (𝟙_ C) ↔
      ribbonSimpleDimensionOver k r i = d := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  rw [scalar_twist_closure r _ _ (twistScalar_smul_id k r i).symm,
    ribbonTrace_id_eq_ribbonSimpleDimensionOver]
  exact (smul_left_injective k (id_nonzero (𝟙_ C))).eq_iff

variable [Fintype I]

/-- The balancing identity on an arbitrary finite labelling of the simples. -/
theorem balancing_on_labels (i j : I) :
    twistScalar k r (e i) * twistScalar k r (e j) * r.sMatrix k (e i) (e j) =
      ∑ l, (fusionMultiplicity k (e i).rep (e j).rep (e l).rep : k) *
        twistScalar k r (e l) * ribbonSimpleDimensionOver k r (e l) := by
  let := Fintype.ofEquiv I e
  rw [sMatrix_balancing_sum_over, ← Equiv.sum_comp e]
  simp only [ribbonTrace_id_eq_ribbonSimpleDimensionOver]

/-- Matching the dimensions and twists compares the whole Hopf-link matrix
by numerical balancing, without a separate computation of its traces. -/
theorem entries_iff_balancing {θ d : I → k}
    (hd : ∀ i, ribbonSimpleDimensionOver k r (e i) = d i)
    (hθ : ∀ i, twistScalar k r (e i) = θ i) :
    (∀ i j, r.sMatrix k (e i) (e j) = S i j) ↔
      ∀ i j, θ i * θ j * S i j =
        ∑ l, (fusionMultiplicity k (e i).rep (e j).rep (e l).rep : k) * θ l * d l := by
  have eq (i j : I) := balancing_on_labels e r (k := k) i j
  simp_rw [hd, hθ] at eq
  constructor
  · intro h i j
    rw [← h, eq]
  · intro h i j
    have nz (l : I) : θ l ≠ 0 := (hθ l) ▸ (Vafa.twistUnit k r (e l)).ne_zero
    apply mul_left_cancel₀ (mul_ne_zero (nz i) (nz j))
    rw [eq, h]

end FusionCenter

namespace RibbonMatrixConditions
variable [Fintype I] [IsAlgClosed k] {e u S τ}

/-- The ribbon reconstructed from the monodromy equations. -/
def ribbon (h : RibbonMatrixConditions e u S τ) : RibbonStructure C :=
  RibbonStructure.ofChannels _ h.channels

variable (h : RibbonMatrixConditions e u S τ)

theorem twist (i : I) : twistScalar k h.ribbon (e i) = (τ i : k) := by
  change (Vafa.twistUnit k h.ribbon (e i) : k) = _
  rw [ribbon, RibbonStructure.ofChannels_twistUnit, Function.comp_apply, Equiv.symm_apply_apply]

theorem dimension (i : I) : ribbonSimpleDimensionOver k h.ribbon (e i) = S u i := by
  rw [← twist_closure_iff, h.twist]
  exact h.dimensions i

theorem entries : ∀ i j, h.ribbon.sMatrix k (e i) (e j) = S i j :=
  (entries_iff_balancing _ _ _ h.dimension h.twist).mpr h.balancing

/-- Necessity of all channel equations for a ribbon structure. -/
theorem of_entries (r : RibbonStructure C) (hu : e u = fusionUnitClass k)
    (hs : ∀ i j, r.sMatrix k (e i) (e j) = S i j)
    (ht : ∀ i, twistScalar k r (e i) = (τ i : k)) :
    RibbonMatrixConditions e u S τ := by
  have he : Vafa.twistUnit k r = τ ∘ e.symm := by
    funext a
    obtain ⟨i, rfl⟩ := e.surjective a
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact Units.ext (ht i)
  have hd (i : I) : ribbonSimpleDimensionOver k r (e i) = S u i := by
    rw [← hs, hu, sMatrix_vacuum_over]
  refine ⟨hu, (RibbonStructure.exists_ribbon_iff _).mp ⟨r, he⟩,
    fun i => ?_, (entries_iff_balancing _ _ _ hd ht).mp hs⟩
  rw [← ht, twist_closure_iff]
  exact hd i

/-- Exact recognition of the unnormalized matrix and simple twist units in
the specified braided fusion category, including degenerate braidings. -/
theorem iff_entries :
    RibbonMatrixConditions e u S τ ↔
      ∃ r : RibbonStructure C, e u = fusionUnitClass k ∧
        (∀ i j, r.sMatrix k (e i) (e j) = S i j) ∧
        ∀ i, twistScalar k r (e i) = (τ i : k) :=
  ⟨fun h => ⟨h.ribbon, h.unit, h.entries, h.twist⟩,
    fun ⟨r, hu, hs, ht⟩ => of_entries r hu hs ht⟩

end RibbonMatrixConditions
end CatLib
