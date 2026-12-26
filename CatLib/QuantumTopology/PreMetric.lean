/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:14:55 +08:00
-/
module

public import CatLib.QuantumTopology.Pointed
public import CatLib.TensorCategory.PreMetricGroupOf
import CatLib.FusionCategory.Pointed.Braided.PreMetricGroup
import CatLib.FusionCategory.Pointed.Braided.NonDegeneracy

/-! # The intrinsic pre-metric group of a pointed category (R607–608)

Relate the multiplicative polarization and the linear polar form. Finiteness
and independence of characters give perfectness even in positive characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace PreMetricForm
variable {G H k : Type*} [CommGroup G] [Finite G] [CommGroup H] [Finite H] [Field k]
  (Q : PreMetricForm k G)

/-- Additive notation for the same quadratic function. -/
def asQuadraticMap : QuadraticMap ℤ (Additive G) (Additive kˣ) :=
  QuadraticMap.ofMul (fun g => Q.q g.toMul) (fun g => Q.inv g.toMul)
    (fun g h t => Q.polar_mul g.toMul h.toMul t.toMul)

def asPreMetricGroup : _root_.PreMetricGroup kˣ where
  carrier := Additive G
  form := Q.asQuadraticMap

@[simp] theorem asQuadraticMap_apply (g : Additive G) :
    (Q.asQuadraticMap g).toMul = Q.q g.toMul := rfl

@[simp] theorem polarBilin_apply (g h : Additive G) :
    (Q.asQuadraticMap.polarBilin g h).toMul = polarization Q.q g.toMul h.toMul := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, sub_sub]
  rfl

theorem isMetric_iff_injective :
    Q.IsMetric ↔ Function.Injective Q.asQuadraticMap.polarBilin := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h g hg
    apply Additive.toMul.injective
    apply h
    intro t
    refine (Q.polarBilin_apply g (Additive.ofMul t)).symm.trans ?_
    rw [hg]
    rfl
  · intro h g hg
    exact Additive.ofMul.injective (h (Additive.ofMul g) (LinearMap.ext fun t =>
      Additive.toMul.injective ((Q.polarBilin_apply _ t).trans (hg t.toMul))))

/-- Trivial radical and perfect pairing agree over every field. -/
theorem isMetric_iff_bijective :
    Q.IsMetric ↔ Function.Bijective Q.asQuadraticMap.polarBilin :=
  Q.isMetric_iff_injective.trans
    (QuadraticMap.polarNondegenerate_iff_bijective_units Q.asQuadraticMap)

theorem isometry_iff (R : PreMetricForm k H) :
    Nonempty (Q.asQuadraticMap.IsometryEquiv R.asQuadraticMap) ↔
      ∃ e : G ≃* H, ∀ g, R.q (e g) = Q.q g :=
  QuadraticMap.nonempty_isometryEquiv_iff_exists_mulEquiv _ _

end PreMetricForm

namespace QuantumTopology
open PointedBraiding
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
  [PointedFusionCategory k C] [BraidedCategory C]

/-- Self-braiding on the actual representatives, in intrinsic coordinates. -/
theorem self_fusionForm (x : (Skeleton C)ˣ) :
    letI := finiteUnits k C
    (β_ (rep x) (rep x)).hom = ((fusionForm k C).q x : k) • 𝟙 _ := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  exact self_spec (split_of_isAlgClosed C k) x

/-- The relation in R607 holds for the particular form constructed by CatLib. -/
theorem preMetricGroupOf :
    letI := finiteUnits k C
    CatLib.TensorCategory.IsPreMetricGroupOf k C (fusionForm k C).asPreMetricGroup := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  exact ⟨rep, units_groupOfSimples k C, fun _ _ i =>
    self_spec_of_iso (split_of_isAlgClosed C k) i.some⟩

theorem centralizes_rep_iff (x y : (Skeleton C)ˣ) :
    letI := finiteUnits k C
    Centralizes (rep x) (rep y) ↔ polarization (fusionForm k C).q x y = 1 := by
  let := AdmitsFusion.ofExisting k C
  let := finiteUnits k C
  rw [polarization, div_eq_one]
  exact (units_groupOfSimples k C).centralize_iff_polar_eq_one (q := (fusionForm k C).q)
    (self_fusionForm k C) x y

theorem transparent_rep_iff (x : (Skeleton C)ˣ) :
    letI := finiteUnits k C
    (∀ Y, Centralizes (rep x) Y) ↔ ∀ y, polarization (fusionForm k C).q x y = 1 := by
  let := AdmitsFusion.ofExisting k C
  let := finiteUnits k C
  simp only [← mugerCenter_iff, polarization, div_eq_one]
  exact (units_groupOfSimples k C).mugerCenter_iff_radical (q := (fusionForm k C).q)
    (self_fusionForm k C) x

theorem metric_iff_muger :
    letI := finiteUnits k C
    (fusionForm k C).IsMetric ↔ IsMugerNondegenerate C := by
  let := AdmitsFusion.ofExisting k C
  let := finiteUnits k C
  obtain ⟨x,hx,hq⟩ := preMetricGroupOf k C
  rw [PreMetricForm.isMetric_iff_injective, ← hasTrivialMugerCenter_iff_isMugerNondegenerate]
  exact (hx.hasTrivialMugerCenter_iff_polarNondegenerate (fusionForm k C).asQuadraticMap
    (fun g => hq g _ ⟨Iso.refl _⟩)).symm

theorem muger_iff_perfect :
    letI := finiteUnits k C
    IsMugerNondegenerate C ↔ Function.Bijective (fusionForm k C).asQuadraticMap.polarBilin :=
  letI := finiteUnits k C
  (metric_iff_muger k C).symm.trans (PreMetricForm.isMetric_iff_bijective _)

end QuantumTopology
end CatLib
