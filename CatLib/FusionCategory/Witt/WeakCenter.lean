/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:05:03 +08:00
-/
module

public import CatLib.FusionCategory.Witt.NilpotentDouble
public import CatLib.FusionCategory.Grading.SolvableProducts
public import CatLib.FusionCategory.Grading.FusionQuotients

/-! # Integral nilpotent witnesses for weakly group-theoretical centers

Natale, Corollary 6.5. Choose the anisotropic representative of the
opposite Witt class, then change the fusion category presenting the
center by a Morita equivalence. Integrality descends from the specified
product to the final witness.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits FusionCenter DeligneTensorProduct
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid FusionCategory.center
  fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Model k}

/-- A weakly group-theoretical integral center admits an integral
nilpotent presentation, cyclically nilpotent when the center is solvable. -/
theorem IsCenter.integral_nilpotent (h : IsCenter X)
    (int : IsIntegralFusion (C := X.C) k) (w : IsWeaklyGroupTheoreticalFusion k X.C) :
    ∃ D : FusionModel.{u+1,u,u} k, IsIntegralFusion (C := D.carrier) k ∧
      IsNilpotentFusion D.carrier ∧
      (IsSolvableFusion k X.C → CyclicallyNilpotentSubcategory (⊤ : ObjectProperty D.carrier)) ∧
      Nonempty (LinearBraidedEquivalence k (Center D.carrier) X.C) := by
  obtain ⟨A,cat,fus,⟨e⟩⟩ := h
  let := isTensorFunctor_of_fusion k (Center.forget A)
  obtain ⟨D,nil,cyc,c⟩ : ∃ D : FusionModel.{u+1,u,u} k, IsNilpotentFusion D.carrier ∧
      (IsSolvableFusion k X.C → CyclicallyNilpotentSubcategory (⊤ : ObjectProperty D.carrier)) ∧
      HaveEquivalentCenters k A D.carrier := by
    by_cases sol : IsSolvableFusion k X.C
    · obtain ⟨D,t,c⟩ := (sol.of_full e.symm.equiv.functor).quotient
        (Center.forget A) (CentralEnd.dominant_forget k)
      exact ⟨D,nilpotent_of_cyclicallyNilpotent k t,fun _ => t,c⟩
    · obtain ⟨D,n,c⟩ := (w.of_full e.symm.equiv.functor).quotient
        (Center.forget A) (CentralEnd.dominant_forget k)
      exact ⟨D,n,fun s => (sol s).elim,c⟩
  obtain ⟨t⟩ := c.nonempty_linearBraidedEquivalence
  let E := t.symm.trans e.symm
  refine ⟨D,?_,nil,cyc,⟨E⟩⟩
  apply (integral_iff_of_dominant k (Center.forget D.carrier) (CentralEnd.dominant_forget k)).mp
  intro Z
  rw [← fusionFPDim_map k E.equiv.functor
    (fun U V => (Functor.Monoidal.μIso E.equiv.functor U V).symm)
    (Functor.Monoidal.εIso E.equiv.functor).symm]
  exact int _

/-- Natale, Corollary 6.5, with one witness for both assertions.
The pointed factor is completely anisotropic and the center equivalence
is linear and braided. -/
theorem integral_nilpotent_center (int : IsIntegralFusion (C := X.C) k)
    (w : IsWeaklyGroupTheoreticalFusion k X.C) :
    ∃ (B : Model k) (D : FusionModel.{u+1,u,u} k),
      IsPointedTensorCategory (C := B.C) ∧ IsCompletelyAnisotropic k B.C ∧
      IsIntegralFusion (C := D.carrier) k ∧ IsNilpotentFusion D.carrier ∧
      (IsSolvableFusion k X.C → CyclicallyNilpotentSubcategory (⊤ : ObjectProperty D.carrier)) ∧
      Nonempty (LinearBraidedEquivalence k (Center D.carrier) (X.tensor B).C) := by
  obtain ⟨B,r,a,p,eq⟩ := integral_representative (X := X.reverse) w int
  have h : IsCenter (X.tensor B) := (class_eq_zero_iff_isCenter _).mp (by
    rw [tensor_class,← eq,reverse_class,add_neg_cancel])
  let := SimpleClass.fintype k B.C
  have t := ClosedSimpleClasses.cyclic_tower (nilpotent_of_pointed (k := k) p)
    (⊤ : ClosedSimpleClasses k B.C)
  rw [ClosedSimpleClasses.property_top] at t
  have s : IsSolvableFusion k B.C := solvable_of_cyclicallyNilpotent t
  have i := (X.tensorProduct B).integral int (Reduces.integral r int)
  obtain ⟨D,d,n,c,E⟩ := h.integral_nilpotent i
    (w.deligne (weaklyGroupTheoretical_of_solvable k s))
  exact ⟨B,D,p,a,d,n,fun sol => c (sol.deligne s),E⟩

end CatLib.Witt
