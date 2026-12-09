import CatLib.FusionCategory.Dimension.Subcategory
import CatLib.FusionCategory.MugerLattice

open CategoryTheory CatLib
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S T : ClosedSimpleClasses k C)

example (h : S < T) : S.fpDim < T.fpDim := ClosedSimpleClasses.strictMono_fpDim h
example : (S ⊔ T).centralizer.property = S.centralizer.property ⊓ T.centralizer.property := by
  rw [ClosedSimpleClasses.centralizer_sup, ClosedSimpleClasses.property_inf]
example : S ⊔ (⊤ : ClosedSimpleClasses k C).centralizer ≤ S.centralizer.centralizer :=
  S.sup_mugerCenter_le_doubleCentralizer

#print axioms CatLib.ClosedSimpleClasses.strictMono_fpDim
#print axioms CatLib.ClosedSimpleClasses.centralizer_sup_mugerCenter
