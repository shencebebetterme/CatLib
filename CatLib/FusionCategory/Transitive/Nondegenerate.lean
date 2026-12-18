/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:37:43 +08:00
-/
module

public import CatLib.FusionCategory.Transitive.Perron
public import CatLib.FusionCategory.MugerIntersection
public import CatLib.FusionCategory.Grading.TannakianClasses
public import CatLib.FusionCategory.OddSquarefree.Transparent
public import CatLib.FusionCategory.Dimension.MugerDecomposition

/-! # Independent Perron dimensions force every subcategory to be nondegenerate -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ

namespace Independent
variable (h : Independent C)
include h

theorem weak (weak : IsWeaklyIntegralFusion (C := C) ℂ) (i : L) : i = u := by
  apply h.invertible
  apply (tensor_dual_trivial_iff_invertible (k := ℂ) i.rep).mp
  apply (trivial_property _).mp
  rw [← h.integral_trivial]
  apply weak.adjoint_le_integral ℂ
  exact fun _ _ _ closed => closed _ ⟨i.rep,True.intro,inferInstance,⟨Iso.refl _⟩⟩

set_option maxHeartbeats 300000 in
theorem weak_subcategory (S : Sub) (weak : ∃ z : ℤ, S.fpDim = z) : S = V := by
  let := SimpleClass.fintype ℂ S.Category
  let := BraidedFusionCategory.ofExisting ℂ S.Category
  have w : IsWeaklyIntegralFusion (C := S.Category) ℂ := weak
  have all := Independent.weak (C := S.Category) (h.subcategory S) w
  apply le_antisymm _ (trivial_le _)
  intro i hi
  obtain ⟨a,ha⟩ := S.simpleEquiv.surjective ⟨i,hi⟩
  obtain ⟨b,hb⟩ := S.simpleEquiv.surjective ⟨u,S.unit⟩
  have e : a = b := (all a).trans (all b).symm
  exact congrArg Subtype.val (ha.symm.trans ((congrArg S.simpleEquiv e).trans hb))

theorem symmetric (S : Sub) (sym : S ≤ S.centralizer) : S = V := by
  let := S.inheritedSymmetry sym
  let := SimpleClass.fintype ℂ S.Category
  exact h.weak_subcategory S ((integral_of_symmetric_over (C := S.Category) ℂ).isWeaklyIntegral ℂ)

theorem nondegenerate (S : Sub) : IsMugerNondegenerate S.Category := by
  rw [S.nondegenerate_iff_inf_centralizer]
  exact h.symmetric _ (inf_le_right.trans (centralizer_antitone inf_le_left))

theorem ambient : IsMugerNondegenerate C := by
  rw [isMugerNondegenerate_iff_centralizer_top ℂ]
  exact h.symmetric _ (centralizer_antitone le_top)

theorem split {S T : Sub} (le : S ≤ T) : T = S ⊔ (T ⊓ S.centralizer) := by
  rw [← inf_sup_of_le S _ T le,S.sup_centralizer_of_nondegenerate (h.nondegenerate S),inf_top_eq]

end Independent

end CatLib.Transitive
