/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:26:41 +08:00
-/
import CatLib.FusionCategory.Dimension.Subcategory
import CatLib.FusionCategory.Dimension.Join
import CatLib.FusionCategory.MugerLattice

noncomputable section
open CategoryTheory CatLib
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S T : ClosedSimpleClasses k C)

example (h : S < T) : S.fpDim < T.fpDim := ClosedSimpleClasses.strictMono_fpDim h
example : (S ⊔ T).fpDim * (S ⊓ T).fpDim = S.fpDim * T.fpDim :=
  (S.fpDim_mul_eq_sup_mul_inf T).symm
example : (S ⊔ T).centralizer.property = S.centralizer.property ⊓ T.centralizer.property := by
  rw [ClosedSimpleClasses.centralizer_sup, ClosedSimpleClasses.property_inf]
example : S ⊔ (⊤ : ClosedSimpleClasses k C).centralizer ≤ S.centralizer.centralizer :=
  S.sup_mugerCenter_le_doubleCentralizer

example (X : C) (h : S.centralizer.property X) : Nonempty
    ((RelativeCenter.positive S.property.ι).obj X ≅ (RelativeCenter.negative S.property.ι).obj X) :=
  (S.mem_centralizer_iff_sectionIso X).mp h

example : (RelativeCenter.forget S.property.ι).Monoidal := inferInstance
example : (RelativeCenter.restrict S.property.ι).Monoidal := inferInstance
example : (RelativeCenter.positive S.property.ι).Monoidal := inferInstance
example : (RelativeCenter.negative S.property.ι).Monoidal := by
  letI := reverseBraiding C
  exact inferInstanceAs ((Center.ofBraided C ⋙ RelativeCenter.restrict S.property.ι).Monoidal)

#print axioms CatLib.ClosedSimpleClasses.strictMono_fpDim
#print axioms CatLib.ClosedSimpleClasses.fpDim_mul_eq_sup_mul_inf
#print axioms CatLib.ClosedSimpleClasses.centralizer_sup_mugerCenter
#print axioms CatLib.ClosedSimpleClasses.mem_centralizer_iff_sectionIso
#print axioms CatLib.RelativeCenter.instMonoidalCenterRestrict
