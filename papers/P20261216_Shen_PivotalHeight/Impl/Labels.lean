/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:36:33 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.AdjointRows
public import CatLib.Models.WZW.SpecialLinearFour.Corners

/-! # The Dynkin labels and invertible rows in the adjoint embedding -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace AdjointRows
open WZW.SpecialLinearFour

def toLabel (a : Weight) : Label :=
  ⟨![a.val.1.val,a.val.2.1.val,a.val.2.2.val], by
    simpa [typeA,WZW.DynkinType.level,WZW.DynkinType.comark,WZW.DynkinType.rank,
      Fin.sum_univ_three] using a.property⟩

theorem toLabel_inj : Function.Injective toLabel := by
  intro a b h
  have eq := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext (Fin.ext (congrFun eq 0))
    (Prod.ext (Fin.ext (congrFun eq 1)) (Fin.ext (congrFun eq 2))))

def alcove : Weight ≃ Label :=
  Equiv.ofBijective toLabel ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨toLabel_inj, size.trans rank.symm⟩)

theorem current_toLabel (i : Fin 4) : toLabel (current i) = corner i := by
  fin_cases i <;> decide +kernel

theorem translate : ∀ i a,
    ((table i).map (fun t => 100*t.1.val + 10*t.2.1.val + t.2.2.val)).count (code (toLabel a)) =
      mult i a := by decide +kernel

/-- The categorical branching calculation and the four simple currents
supply all the data used by the direct rank formula. -/
def fromWZW {M : Witt.Model ℂ} {R : M.C} [MonObj R]
    {e : Fin 3 ≃ SimpleClass (LocalModules R)}
    (lab : Label ≃ SimpleClass M.C)
    (c : Fin 4 → (Skeleton M.C)ˣ) (bij : Function.Bijective c)
    (mul : ∀ i j, c (i+j) = c i * c j)
    (rows : ∀ i, row ℂ (c i) = lab (corner i))
    (m : ∀ i a, Module.finrank ℂ ((lab a).rep ⟶ branch e i) =
      ((table i).map (fun t => 100*t.1.val + 10*t.2.1.val + t.2.2.val)).count (code a)) :
    Embedding e where
  lab := alcove.trans lab
  coeff i a := (m i (toLabel a)).trans (translate i a)
  group := Equiv.ofBijective c bij
  add := mul
  labels i := (rows i).trans (congrArg lab (current_toLabel i).symm)

end AdjointRows
end CatLib.PivotalHeight
