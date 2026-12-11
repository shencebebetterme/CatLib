import CatLib.FusionCategory.Dimension.CategoricalCentralizer

open CategoryTheory CatLib CatLib.ClosedSimpleClasses
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (A B : ClosedSimpleClasses k C)

example : (A ⊓ B.centralizer).categoricalDim * B.categoricalDim =
    (B ⊓ A.centralizer).categoricalDim * A.categoricalDim :=
  A.categoricalDim_inf_centralizer_mul B

example : A.categoricalDim * A.centralizer.categoricalDim =
    (⊤ : ClosedSimpleClasses k C).categoricalDim * (A ⊓ (⊤ : ClosedSimpleClasses k C).centralizer).categoricalDim :=
  A.categoricalDim_mul_centralizer

#print axioms CatLib.ClosedSimpleClasses.categoricalDim_eq_intrinsic
#print axioms CatLib.ClosedSimpleClasses.sum_weightedColumn
#print axioms CatLib.ClosedSimpleClasses.categoricalDim_mul_centralizer
#print axioms CatLib.ClosedSimpleClasses.categoricalDim_ne_zero
#print axioms CatLib.ClosedSimpleClasses.categoricalDim_mul_eq_sup_mul_inf_of_nondegenerate
