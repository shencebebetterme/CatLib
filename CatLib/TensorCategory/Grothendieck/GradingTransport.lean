/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:51:38 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.MappedSeries
public import CatLib.TensorCategory.GrothendieckBasis
public import CatLib.FusionRing.Grading.Relabeling

/-! # Transport of composition coefficients and universal gradings

The coefficients of products in the composition basis count factors
of a tensor product. Exact functors preserving simples transport their
support, and preserve the coefficients themselves when they distinguish
simple classes. For tensor equivalences this also compares the universal
grading presentations over possibly different fields.
-/

@[expose] public section
noncomputable section
namespace CatLib.GrothendieckRing
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (k l : Type*) [Field k] [Field l]
    {C D : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MultiringCategory k C]
    [Category* D] [Abelian D] [Linear l D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MultiringCategory l D]

theorem composition_coeff_tensor (i j r : SimpleClass C) :
    (compositionPositiveBasis k).coeff i j r = coordinates k (of (i.rep ⊗ j.rep)) r := by
  change coordinates k (compositionBasis k i * compositionBasis k j) r = _
  rw [compositionBasis_apply, compositionBasis_apply, of_tensor]

section Exact
variable (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (sim : ∀ X, Simple X → Simple (F.obj X))
local notation "m" => SimpleClass.map F sim

theorem coordinates_image (inj : Function.Injective (m)) (X : C) (i : SimpleClass C) :
    coordinates l (of (F.obj X)) (m i) = coordinates k (of X) i := by
  let s := (LocallyFinite.finite_length (k := k) X).some
  rw [coordinates_count l (s.map F sim), coordinates_count k s, s.count_factors_map F sim inj]

theorem coordinates_image_ne_zero_iff (X : C) (j : SimpleClass D) :
    coordinates l (of (F.obj X)) j ≠ 0 ↔
      ∃ i, (m i) = j ∧ coordinates k (of X) i ≠ 0 := by
  let s := (LocallyFinite.finite_length (k := k) X).some
  simp only [coordinates_count l (s.map F sim), coordinates_count k s,
    s.factors_map F sim, Ne, Nat.cast_eq_zero, Multiset.count_eq_zero, not_not, Multiset.mem_map]
  exact exists_congr fun _ => and_comm

variable [F.Monoidal]
local notation "B" => compositionPositiveBasis (C := C) k
local notation "E" => compositionPositiveBasis (C := D) l

omit [MonoidalPreadditive C] [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in
theorem composition_coeff_image_eq (i j : SimpleClass C) (t : SimpleClass D) :
    (E).coeff (m i) (m j) t = coordinates l (of (F.obj (i.rep ⊗ j.rep))) t := by
  let q := SimpleClass.repMapIso F sim
  rw [composition_coeff_tensor, of_iso ((q i ⊗ᵢ q j) ≪≫ Functor.Monoidal.μIso F _ _)]

/-- The image of the support is exact even if simple labels coincide in the target. -/
theorem composition_coeff_image_ne_zero_iff (i j : SimpleClass C) (t : SimpleClass D) :
    (E).coeff (m i) (m j) t ≠ 0 ↔ ∃ r, (m r) = t ∧ (B).coeff i j r ≠ 0 := by
  simp only [composition_coeff_image_eq l F sim, composition_coeff_tensor k,
    coordinates_image_ne_zero_iff k l F sim]

theorem composition_coeff_image (inj : Function.Injective (m)) (i j r : SimpleClass C) :
    (E).coeff (m i) (m j) (m r) = (B).coeff i j r := by
  rw [composition_coeff_image_eq l F sim, composition_coeff_tensor k, coordinates_image k l F sim inj]

end Exact

variable (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]
local notation "L" => SimpleClass.equivOfEquivalence F.asEquivalence
local notation "Bc" => compositionPositiveBasis (C := C) k
local notation "Ed" => compositionPositiveBasis (C := D) l

/-- Tensor equivalence preserves all Jordan–Hölder multiplication
coefficients. No compatibility between the ground fields is required. -/
theorem composition_coeff_equivalence (i j r : SimpleClass C) :
    (Ed).coeff (L i) (L j) (L r) = (Bc).coeff i j r :=
  composition_coeff_image k l F (fun X _ => simple_obj F X) (L).injective i j r

/-- Transport the universal grading presentation by a tensor equivalence. -/
def universalGradingOfEquivalence :
    (Bc).UniversalGradingGroup ≃* (Ed).UniversalGradingGroup :=
  PositiveBasis.universalGradingCongr (B := (Bc)) (E := (Ed)) (L) (fun i j r => by
    rw [composition_coeff_equivalence k l F])

theorem universalGradingOfEquivalence_degree (i : SimpleClass C) :
    universalGradingOfEquivalence k l F ((Bc).universalGrading.degree i) =
      (Ed).universalGrading.degree (L i) :=
  PositiveBasis.universalGradingCongr_degree (B := (Bc)) (E := (Ed)) (L) (fun i j r => by
    rw [composition_coeff_equivalence k l F]) i

end CatLib.GrothendieckRing
