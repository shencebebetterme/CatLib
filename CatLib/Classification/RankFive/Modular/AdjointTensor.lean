/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:09:51 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointModels
public import CatLib.Classification.RankFive.Modular.AdjointTower
public import CatLib.Modular.HopfLinkCharacters
public import CatLib.Modular.ReverseRibbonData
public import CatLib.TensorCategory.Equivalence.GlobalDimension

/-! # Forgetting the braiding in the adjoint A₂ family

The intrinsic dimension determines the linear tensor category. Every
realization admits a braiding and has two opposite orientations.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
open scoped Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

section Braided
variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D]
    {e : Fin 5 ≃ SimpleClass C} {f : Fin 5 ≃ SimpleClass D}
    (h : categoryTable ℂ e = rule) (k : categoryTable ℂ f = rule)
    (r : RibbonStructure C) (s : RibbonStructure D)
local notation "d" => ribbonSimpleDimensionOver ℂ r
local notation "t" => twistScalar ℂ r (e 3)
local notation "w" => twistScalar ℂ s (f 3)
include h

theorem global_dimension : globalDim ℂ C = 7 * d (e 3) ^ 2 :=
  pivotal_global h _ r.isSpherical

include k

theorem global_dimension_eq_iff :
    globalDim ℂ C = globalDim ℂ D ↔ t = w ∨ t = w⁻¹ :=
  parameter_iff h k _ r.isSpherical _ s.isSpherical ((primitive h r).ne_zero (by decide))
    ((primitive k s).ne_zero (by decide)) (dim h r) (dim k s)

theorem reversed_iff :
    @IsBraidedEquivalent ℂ _ C _ _ _ _ D _ _ _ _ _ (reverseBraiding D) ↔ t = w⁻¹ := by
  rw [← reverseRibbon_twist_over ℂ s (f 3)]
  let sr := s.reverse
  let := reverseBraiding D
  let := BraidedFusionCategory.ofExisting ℂ D
  exact braided_iff h k r sr

theorem marked_of_twist (eq : t = twistScalar ℂ s (f 3)) :
    ∃ F : C ≌ D, F.functor.Linear ℂ ∧ Nonempty F.functor.Monoidal ∧
      ∀ i, SimpleClass.equivOfEquivalence F (e i) = f i := by
  obtain ⟨F,j⟩ := marked_braided h k r s eq
  exact ⟨F.equiv,F.linear,⟨F.braided.toMonoidal⟩,j⟩

end Braided

section Fusion

variable {C D : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* D] [FusionCategory ℂ D]
    {e : Fin 5 ≃ SimpleClass C} {f : Fin 5 ≃ SimpleClass D}
    (h : categoryTable ℂ e = rule) (k : categoryTable ℂ f = rule)
include h

/-- The fusion table alone forces the existence of a braiding. -/
theorem admits_braiding : Nonempty (BraidedCategory C) := by
  obtain ⟨B,c,b,E,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model ℂ C
  let := Functor.additive_of_preserves_binary_products E.functor
  let a := e.trans (SimpleClass.equivOfEquivalence E)
  have ha : categoryTable ℂ a = rule := (categoryTable_of_equivalence E e).trans h
  obtain ⟨p,hp⟩ := spherical ha
  obtain ⟨q,nq,d⟩ := pivotal_parameter ha p hp
  obtain ⟨σ,j⟩ := realizes nq
  let M := model σ.toRingEquiv
  let := BraidedFusionCategory.ofExisting ℂ M.C
  have v : pivotalDimension ℂ p (a 3).rep = ribbonSimpleDimensionOver ℂ M.ribbon (M.labels 3) := by
    have w : twistScalar ℂ M.ribbon (M.labels 3) = q := j
    rw [dim M.table_eq M.ribbon,w]
    exact d
  obtain ⟨F,_,⟨m⟩,_⟩ := compare_tensor_small ha p hp M.table_eq M.ribbon v
  exact ⟨BraidedCategory.ofFullyFaithful (E.functor ⋙ F.functor)⟩

include k

/-- The tensor comparison identifies the prescribed labels, even when
the two dual simples are numbered in opposite orders. -/
theorem marked_tensor (w : globalDim ℂ C = globalDim ℂ D) :
    ∃ F : C ≌ D, F.functor.Linear ℂ ∧ Nonempty F.functor.Monoidal ∧
      ∀ i, SimpleClass.equivOfEquivalence F (e i) = f i := by
  obtain ⟨c⟩ := admits_braiding h
  obtain ⟨d⟩ := admits_braiding k
  let := BraidedFusionCategory.ofExisting ℂ C
  let := BraidedFusionCategory.ofExisting ℂ D
  obtain ⟨r⟩ := ribbon h
  obtain ⟨s⟩ := ribbon k
  rcases (global_dimension_eq_iff h k r s).mp w with a|a
  · exact marked_of_twist h k r s a
  rw [← reverseRibbon_twist_over ℂ s (f 3)] at a
  let sr := s.reverse
  let := reverseBraiding D
  let := BraidedFusionCategory.ofExisting ℂ D
  exact marked_of_twist h k r sr a

/-- The intrinsic global dimension classifies all tensor realizations. -/
theorem tensor_iff : IsTensorEquivalent ℂ C D ↔ globalDim ℂ C = globalDim ℂ D := by
  refine ⟨IsTensorEquivalent.globalDim_eq,fun eq => ?_⟩
  obtain ⟨F,l,⟨m⟩,_⟩ := marked_tensor h k eq
  exact (isTensorEquivalent_iff ℂ C D).mpr
    ⟨F,m,Functor.additive_of_preserves_binary_products _,l⟩

end Fusion

variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D]
    {e : Fin 5 ≃ SimpleClass C} {f : Fin 5 ≃ SimpleClass D}
    (h : categoryTable ℂ e = rule) (k : categoryTable ℂ f = rule)
    (r : RibbonStructure C) (s : RibbonStructure D)
local notation "d" => ribbonSimpleDimensionOver ℂ r
local notation "t" => twistScalar ℂ r (e 3)
local notation "w" => twistScalar ℂ s (f 3)
include h

include k

theorem tensor_iff_twist : IsTensorEquivalent ℂ C D ↔ t = w ∨ t = w⁻¹ :=
  (tensor_iff h k).trans (global_dimension_eq_iff h k r s)

theorem tensor_iff_braided_or_reverse :
    IsTensorEquivalent ℂ C D ↔ IsBraidedEquivalent ℂ C D ∨
      @IsBraidedEquivalent ℂ _ C _ _ _ _ D _ _ _ _ _ (reverseBraiding D) := by
  obtain ⟨r⟩ := ribbon h
  obtain ⟨s⟩ := ribbon k
  rw [tensor_iff_twist h k r s,braided_iff h k r s,reversed_iff h k r s]

end CatLib.AdjointThreeFour
