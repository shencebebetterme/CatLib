/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:38:44 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordPeriod
public import CatLib.FusionCategory.Indicators.AdjointWinding
public import CatLib.FusionCategory.Indicators.OneStrand

/-! # Adjoint indicator bounds for finite tensor categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalCategory
set_option maxHeartbeats 650000
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
open Radford
set_option backward.isDefEq.respectTransparency false

omit [RightRigidCategory C] in
private theorem unit_comparison {F : C ⥤ C} (a : Tensorator F) (u : 𝟙_ C ≅ F.obj (𝟙_ C))
    (e : (ρ_ (𝟙_ C)).hom ≫ u.hom = (u.hom ⊗ₘ u.hom) ≫
      (a _ _).hom ≫ F.map (ρ_ (𝟙_ C)).hom) : IsUnitComparison a u := by
  unfold IsUnitComparison
  apply (cancel_epi (u.hom ⊗ₘ u.hom)).mp
  rw [← assoc (u.hom ⊗ₘ _) (_ ⊗ₘ _),tensorHom_comp_tensorHom,Iso.hom_inv_id,id_tensorHom_id,id_comp,
    ← assoc (a _ _).hom,← assoc,← e,assoc,Iso.hom_inv_id,comp_id]

abbrev PeriodIso (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] (r : ℕ) :=
  TensorComparison (powerTensor (rightTensorator C) 0) (powerTensor (rightTensorator C) r)

variable {r : ℕ}

/-- A tensor comparison automatically agrees with the canonical unit map. -/
def Return.ofComparison (u : PeriodIso C r) : Return C r where
  iso := u.iso
  tensor X Y := (id_comp _).symm.trans (u.tensor X Y)
  unit := by
    let a := powerTensor (rightTensorator C) r
    let i : 𝟭 C ≅ power (doubleDual C) r := u.iso
    let U := 𝟙_ (PivotalPair C)
    apply congrArg Iso.hom (show i.app (𝟙_ C) = iterLift U r from ?_)
    apply (existsUnique_unit a (iterLift U r)).unique
    · apply unit_comparison
      have h : i.hom.app (𝟙_ C ⊗ 𝟙_ C) =
          (i.hom.app (𝟙_ C) ⊗ₘ i.hom.app (𝟙_ C)) ≫ (a _ _).hom :=
        (id_comp _).symm.trans (u.tensor _ _)
      have e := i.hom.naturality (ρ_ (𝟙_ C)).hom
      rw [h,assoc] at e
      exact e
    · apply unit_comparison
      have e := iterLift_natural (ρ_ U).hom r
      rw [iterLift_tensor,assoc] at e
      exact e

section Finite
variable (k : Type*) [Field k] [IsAlgClosed k] (B : Type*) [Category* B]
  [FiniteTensorCategory k B]

def leastReturn : Return B (doubleDualOrder k B) :=
  Return.ofComparison (doubleDualOrder_spec k B).some

/-- Theorem 6.7, with the least period supplied by Radford's theorem. -/
theorem finite_period (m : ℕ) :
    orderOf (step k (finiteAdjoint k B) m) ∣ (m+1)*doubleDualOrder k B :=
  orderOf_dvd_of_pow_eq_one (adjoint_order (CentralEnd.finiteAdjunction k B).2 k (leastReturn k B) m)

theorem finite_periodic (m : ℕ) :
    Function.Periodic (positive k (finiteAdjoint k B) m) (((m+1)*doubleDualOrder k B : ℕ) : ℤ) :=
  adjoint_periodic (CentralEnd.finiteAdjunction k B).2 k (leastReturn k B) m

theorem finite_mem_roots (m : ℕ) (j : ℤ) :
    positive k (finiteAdjoint k B) m j ∈
      Subring.closure {z : k | z ^ ((m+1)*doubleDualOrder k B) = 1} :=
  adjoint_mem_roots (CentralEnd.finiteAdjunction k B).2 k (leastReturn k B) m j

end Finite

end CatLib.FusionCenter.PivotalPair
