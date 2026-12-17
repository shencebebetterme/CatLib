/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.AlgebraX5.Contractions
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Connection

/-! # From the two trivalent matrices at vertex 4 to Proposition 8.1

The two remote matrices and the cap are independent of the coefficients
of the multiplication. The polar form follows by evaluating the left and
right trees separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.AlgebraX5
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

def slot (i k : Fin 2) : Fin 25 :=
  ⟨Columns.first + 2*i.val + k.val, by unfold Columns.first; omega⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {U : C}

/-- Two elementary transported rows and the cap, in the left path bases. -/
structure Transport (U : C) extends PathFrame U slot where
  capRow : (α_ U U U).hom ≫ U ◁ cap 1 ≫ (ρ_ U).hom =
    toPathFrame.out.symm fun j => Columns.coeff (Columns.column j).cap
  toScalar : ∀ i, (α_ U U U).hom ≫ U ◁ v i ≫ cap 1 =
    toPathFrame.toUnit.symm fun j => Columns.coeff (Columns.unit i j)
  remote : ∀ i, toPathFrame.Remote (v i) fun j k => Columns.coeff (Columns.entry j i k)

namespace Transport
variable (a : Transport U)

theorem entry (i k : Fin 2) (j : Fin 25) :
    a.out (defect (a.v i) (a.v k)) j =
    Columns.left j i k - Columns.coeff (Columns.entry j i k) := by
  rw [defect, map_sub, Pi.sub_apply, a.tree_row, a.remote_entry (a.remote i)]
  unfold Columns.left
  congr 1
  apply if_congr _ rfl rfl
  rw [Fin.ext_iff]
  exact eq_comm

/-- Build all four columns, including the mixed coefficient. -/
def cells : Cells U where
  scalar := a.cap
  tri := a.v
  unit := a.toUnit
  out := a.out
  left i j := by rw [a.unit, PathFrame.toUnit, Module.Basis.equivFun_self]
  right i j := by rw [a.toScalar, LinearEquiv.apply_symm_apply, Columns.unit_coeff]
  cap j := by
    rw [K, neg_sub, map_sub, Pi.sub_apply, a.cap_row, a.capRow, LinearEquiv.apply_symm_apply]
    exact (Columns.contractions j).1
  first j := by rw [a.entry]; exact (Columns.contractions j).2.1
  mixed j := by
    rw [map_add, Pi.add_apply, a.entry, a.entry]
    exact (Columns.contractions j).2.2.1
  last j := by rw [a.entry]; exact (Columns.contractions j).2.2.2

end Transport
end CatLib.MoritaClassification.AlgebraX5
