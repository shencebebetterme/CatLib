/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:40:11 +08:00
-/
module

public import CatLib.FusionCategory.Braid.CommonBoson
public import CatLib.FusionCategory.DrinfeldDimension
public import CatLib.FusionCategory.Witt.IntegralBraided

/-! # Nondegenerate integral categories of simple degrees at most two -/

@[expose] public section
noncomputable section
namespace CatLib.DegreeTwo
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]

/-- A simple fixed by tensoring with an object of Drinfeld dimension one
centralizes that object. No ribbon structure needs to be chosen. -/
theorem centralizes_fixed {X Y : C} [Simple Y] (e : X ⊗ Y ≅ Y)
    (d : drinfeldDimension k X = 1) : Centralizes X Y := by
  let := Simple.of_iso e
  let s := split_of_isAlgClosed C k
  obtain ⟨z,h⟩ := exists_unit_smul_id (@s (X ⊗ Y) inferInstance) (doubleBraiding X Y)
  have t := drinfeldIso_tensor X Y
  rw [h,Linear.smul_comp,Category.id_comp] at t
  have r := (congrArg (quantumDimension k) t).trans (quantumDimension_tensor k _ _)
  have a : (z : k) * drinfeldDimension k (X ⊗ Y) = drinfeldDimension k X * drinfeldDimension k Y :=
    ((quantumDimensionLinear k (X ⊗ Y)).map_smul (z : k) (drinfeldIso (X ⊗ Y)).hom).symm.trans r
  have eq : drinfeldDimension k (X ⊗ Y) = drinfeldDimension k Y :=
    quantumDimension_conjugate k e _ _ (drinfeldIso_natural e.hom)
  rw [eq,d] at a
  change (doubleBraiding X Y).hom = 𝟙 _
  rw [h,mul_right_cancel₀ (simple_quantumDimension_ne_zero k (drinfeldIso Y)) a,one_smul]

theorem nilpotent_of_nondegenerate (s : Small k C) (nd : IsMugerNondegenerate C) :
    IsNilpotentFusion C := by
  let := SimpleClass.fintype k C
  by_contra n
  obtain ⟨i,a,g,_,ha,aX,hg,ng,gX,fix⟩ := common_stabilizer s n
  have f (j : SimpleClass C) (hj : ¬ IsTensorInvertible j.rep) :=
    (invertible_occurs_dual_iff k hg j).mp (fix j hj)
  have d : drinfeldDimension k g.rep = 1 := by
    by_contra ne
    exact not_tensor_iso_of_drinfeldDimension k (centralizes_entry hg aX) ne (f a ha)
  apply ng
  apply (isMugerNondegenerate_iff k).mp nd
  intro j
  by_cases hj : IsTensorInvertible j.rep
  · exact (centralizes_entry hj gX).symm
  · exact centralizes_fixed (f j hj).some d

/-- Natale, Theorem 1.2. -/
theorem groupTheoretical [CharZero k] (int : IsIntegralFusion (C := C) k)
    (nd : IsMugerNondegenerate C) (bound : ∀ X : C, Simple X → fusionFPDim k X ≤ 2) :
    IsGroupTheoreticalFusion k C := by
  have s : Small k C := by
    intro i
    obtain ⟨n,d⟩ := int i.rep
    have p := fusionFPDim_rep_pos k i
    have b := bound i.rep inferInstance
    rw [d] at p b ⊢
    have pos : 0 < n := by exact_mod_cast p
    have le : n ≤ 2 := by exact_mod_cast b
    exact_mod_cast (show n = 1 ∨ n = 2 by omega)
  exact groupTheoretical_of_integral_nilpotent_braided int (nilpotent_of_nondegenerate s nd)

end CatLib.DegreeTwo
