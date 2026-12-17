/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.DiagramExtension
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Overlap

/-! # The crossed product obstruction in Theorem 7.2

The four-row certificate applies to the induction column of any
Morita partner, by transport of the positive ribbon. The overlap is
the number of simples of the given module category.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Diagram
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
attribute [local instance] centerRigid fusionCategory_center

/-- Entries for the extension, in the labeling used by the four-row identity.
The last field specifies the decomposition of the induced tensor unit. -/
structure ExtensionCenter (C : Type*) [Category* C] [FusionCategory ℂ C] where
  p : PivotalStructure C
  spherical : p.IsSpherical
  positive : HeckeCenter.Positive p spherical
  e : Fin 74 ≃ SimpleClass (Center C)
  unit : e 8 = fusionUnitClass ℂ
  twisted : Bool
  z : ℂ
  prim : IsPrimitiveRoot z 60
  entries : ∀ i, ∃ b : Fin 74 → ℤ, ∀ j, phase twisted j = 0 →
    120 * sphericalS p spherical (e (row i)) (e j) =
      (rational i j : ℂ) + b j * (Real.sqrt 5 : ℂ)
  twists : ∀ i, twistScalar ℂ (ribbonCenterOfSpherical ℂ p spherical) (e i) = z ^ phase twisted i
  induction : ∀ i, Restriction.vacuum (e i) = regular i

namespace ExtensionCenter
section Comparison
variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    (h : ExtensionCenter C)

theorem bound (E : LinearBraidedEquivalence ℂ (Center C) (Center D)) :
    4 ≤ ∑ i, regular i * Restriction.vacuum
      (SimpleClass.mapEquivalence E.equiv.functor (h.e i)) := by
  let := FusionCategory.center ℂ C
  let := FusionCategory.center ℂ D
  let := BraidedFusionCategory.ofExisting ℂ (Center C)
  let := BraidedFusionCategory.ofExisting ℂ (Center D)
  have pos : PositiveRibbon (ribbonCenterOfSpherical ℂ h.p h.spherical) := h.positive
  have pc := (pseudoUnitary_center_iff C).mp (pseudoUnitary_iff_positiveRibbon.mpr ⟨_,pos⟩)
  obtain ⟨q,hq,positive⟩ := exists_positive_center_pivot (pseudoUnitary_of_centers E pc)
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  let r := ribbonCenterOfSpherical ℂ q hq
  let e := h.e.trans (SimpleClass.equivOfEquivalence E.equiv)
  let := Fintype.ofEquiv (Fin 74) e
  let S := sphericalS q hq
  have unit : e 8 = fusionUnitClass ℂ := by
    let g : (e 8).rep ≅ (fusionUnitClass (C := Center D) ℂ).rep :=
      SimpleClass.mapRepIso E.equiv.functor (h.e 8) ≪≫
      E.equiv.functor.mapIso (eqToIso (congrArg SimpleClass.rep h.unit) ≪≫
        fusionUnitClassRepIso ℂ) ≪≫ (Functor.Monoidal.εIso E.equiv.functor).symm ≪≫
        (fusionUnitClassRepIso ℂ).symm
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨g⟩
  refine rank_bound (v := fun j => Restriction.vacuum (e j)) h.twisted h.prim
    (fun i j => S (e i) (e j)) ?_ (by rw [unit, Restriction.vacuum_unit]) ?_ ?_
  · intro i
    obtain ⟨b,hb⟩ := h.entries i
    refine ⟨b, fun j hj => Eq.trans ?_ (hb j hj)⟩
    apply congrArg (120 * ·)
    exact congrArg₂ (· / ·) (pos.sMatrix_map positive E (h.e (row i)) (h.e j))
      (spherical_sum_eq_of_centers E h.p q h.spherical hq).symm
  · intro i
    exact (Equiv.sum_comp e (fun k => S (e i) k * Restriction.vacuum k)).trans
      (Restriction.s_fixed q hq r (centerBraidingTwist_induced q) (e i))
  · intro i
    have eq : twistScalar ℂ r (e i) = h.z ^ phase h.twisted i :=
      (pos.twist_map positive E (h.e i)).trans (h.twists i)
    rw [← eq]
    exact Restriction.twist_fixed q r (centerBraidingTwist_induced q) (e i)

end Comparison

universe u v
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C] (h : ExtensionCenter C)
    (M : SemisimpleModuleModel.{v} ℂ C)

include h in
theorem rank_ge_four : 4 ≤ Nat.card (SimpleClass M.carrier) := by
  let := Fintype.ofEquiv (Fin 74) h.e
  let ex : IsExactModuleAction C M.carrier := fun _ _ _ => projective_of_semisimple M.semisimple _
  rw [← M.comparison.overlap ex, ← h.e.sum_comp]
  simp_rw [h.induction]
  exact h.bound (M.comparison.braidedCenterEquivalence ex)

include h in
theorem no_two : Nat.card (SimpleClass M.carrier) ≠ 2 := by
  have := h.rank_ge_four M
  omega

end ExtensionCenter
end CatLib.MoritaClassification.Diagram
