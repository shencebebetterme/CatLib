/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:24:09 +08:00
-/
module

public import CatLib.FusionCategory.Witt.AnisotropicClasses
public import CatLib.FusionCategory.Witt.TensorList
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
public import CatLib.FusionCategory.Grading.ComponentBimodule

/-! # Simple, nonpointed and completely anisotropic categories

Property S of Davydov, Müger, Nikshych and Ostrik is expressed using the
lattice of fusion subcategories. For such a category every nonunit simple
generates, even after replacing it by its product with its dual.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace ClosedSimpleClasses

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

theorem rank_two_cases (r : Nat.card (SimpleClass C) = 2) (S : ClosedSimpleClasses k C) :
    S = trivial k ∨ S = ⊤ := by
  by_cases h : ∀ i ∈ S, i = fusionUnitClass k
  · exact .inl (le_antisymm (fun i hi => h i hi) S.trivial_le)
  push Not at h
  obtain ⟨i,hi,ne⟩ := h
  right
  apply top_unique
  intro j _
  by_cases e : j = fusionUnitClass k
  · exact e.symm ▸ S.unit
  exact ((Nat.card_eq_two_iff' (fusionUnitClass k)).mp r).unique ne e ▸ hi

/-- The adjoint product of either component of a tensor product belongs
to every fusion subcategory containing the tensor product. -/
theorem adjoint_right [BraidedCategory C] (S : ClosedSimpleClasses k C)
    (A B : C) [Simple A] (h : S.property (A ⊗ B)) :
    S.property (B ⊗ Bᘁ) := by
  let := SimpleClass.fintype k C
  have m := S.property.prop_of_iso (β_ A B) h
  have t := S.isTensor.tensor m (S.rightDual_mem m)
  let e := whiskerLeftIso (B ⊗ A) (rightDualTensorIso B A) ≪≫ (α_ B A (Aᘁ ⊗ Bᘁ))
  let r := (FusionCategory.tensorDualRetract k A (Bᘁ) (id_nonzero _)).map (tensorLeft B)
  let : Mono r.i := mono_of_mono_fac r.retract
  exact S.property.prop_of_mono r.i (S.property.prop_of_iso e t)

end ClosedSimpleClasses

namespace Witt
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Model k}

/-- A nondegenerate category with property S has no proper nontrivial
fusion subcategories and is nonpointed and completely anisotropic. -/
structure Model.PropertyS (X : Model k) : Prop where
  simple : ∀ S : ClosedSimpleClasses k X.C, S = ClosedSimpleClasses.trivial k ∨ S = ⊤
  nonpointed : ¬ IsPointedTensorCategory (C:=X.C)
  anisotropic : IsCompletelyAnisotropic k X.C

namespace Model.PropertyS

theorem reverse (s : X.PropertyS) : X.reverse.PropertyS := by
  refine ⟨s.simple,s.nonpointed,(anisotropic_iff_minimal_dimension _).mpr ?_⟩
  intro Y e
  apply (anisotropic_iff_minimal_dimension X).mp s.anisotropic Y.reverse
  rw [reverse_class,← e,reverse_class,neg_neg]

theorem class_ne_zero (s : X.PropertyS) : classOf X ≠ 0 := by
  intro z
  have d := (class_eq_zero_of_anisotropic_iff (X:=X) s.anisotropic).mp z
  apply s.nonpointed
  intro V v
  let : Simple (𝟙_ X.C) := FusionCategory.simpleUnit k
  have eq := (fusionGlobalFPDim_eq_one_iff_unitClass k).mp d (SimpleClass.of V)
  exact isTensorInvertible_unit.of_iso (SimpleClass.of_eq_iff.mp eq).some.symm

theorem eq_iff (s : X.PropertyS) (t : Y.PropertyS) :
    classOf X = classOf Y ↔ Nonempty (LinearBraidedEquivalence k X.C Y.C) :=
  class_eq_iff_braided (X:=X) (Y:=Y) s.anisotropic t.anisotropic

theorem neg_iff (s : X.PropertyS) (t : Y.PropertyS) :
    classOf X = -classOf Y ↔ Nonempty (LinearBraidedEquivalence k X.C Y.reverse.C) := by
  rw [← reverse_class]
  exact s.eq_iff t.reverse

omit [CharZero k] in
theorem exists_nonunit (s : X.PropertyS) :
    ∃ V : X.C, Simple V ∧ ¬ Nonempty (V ≅ 𝟙_ X.C) := by
  by_contra! h
  exact s.nonpointed (fun V v => isTensorInvertible_unit.of_iso (h V v).some.symm)

omit [CharZero k] in
theorem invertible_unit (s : X.PropertyS) {V : X.C} [Simple V] (v : IsTensorInvertible V) :
    Nonempty (V ≅ 𝟙_ X.C) := by
  let : Simple (𝟙_ X.C) := FusionCategory.simpleUnit k
  rcases s.simple (invertibles k X.C) with e|e
  · have h : SimpleClass.of V ∈ invertibles k X.C := v.of_iso (SimpleClass.repOfIso V).symm
    rw [e] at h
    exact SimpleClass.of_eq_iff.mp h
  exfalso
  apply s.nonpointed
  intro W w
  have h : SimpleClass.of W ∈ invertibles k X.C := by rw [e];trivial
  exact (show IsTensorInvertible (SimpleClass.of W).rep from h).of_iso (SimpleClass.repOfIso W)

omit [CharZero k] in
theorem top_of_adjoint (s : X.PropertyS) (S : ClosedSimpleClasses k X.C) {V : X.C}
    [Simple V] (ne : ¬ Nonempty (V ≅ 𝟙_ X.C)) (m : S.property (V ⊗ Vᘁ)) : S = ⊤ := by
  refine (s.simple S).resolve_left fun e => ne (s.invertible_unit ?_)
  rw [e,trivial_property] at m
  exact (tensor_dual_trivial_iff_invertible (k:=k) V).mp m

omit [CharZero k] in
theorem top_of_simple (s : X.PropertyS) (S : ClosedSimpleClasses k X.C) {V : X.C}
    [Simple V] (ne : ¬ Nonempty (V ≅ 𝟙_ X.C)) (m : S.property V) : S = ⊤ := by
  let := SimpleClass.fintype k X.C
  exact s.top_of_adjoint S ne (S.isTensor.tensor m (S.rightDual_mem m))

end Model.PropertyS
end Witt
end CatLib
