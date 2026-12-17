/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:54:38 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.DualOf
public import CatLib.HopfAlgebra.ComoduleTensor.Monoidal
public import CatLib.HopfAlgebra.AntipodeComultiplication

/-! # The dual right comodule and its underlying linear dual (EGNO 5.3.8) -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule
open CategoryTheory RightCoaction HopfAlgebra
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k H : Type u} [Field k] [Ring H]

section
variable [Bialgebra k H] (X : FiniteRightComodule k H) (s : H →ₗ[k] H)
  (hs : ∀ a, Coalgebra.comul (R := k) (s a) =
    TensorProduct.map s s (TensorProduct.comm k H H (Coalgebra.comul (R := k) a)))
  (hc : ∀ a, Coalgebra.counit (R := k) (s a) = Coalgebra.counit (R := k) a)

/-- Transpose the coaction and apply a coalgebra antihomomorphism to the coefficients. -/
def dualOf : FiniteRightComodule k H := (X.coaction.dualOf s hs hc).toFiniteRightComodule

/-- The vector space of the dual comodule is the linear dual of the original space. -/
def dualOfEquiv : (dualOf X s hs hc).obj ≃ₗ[k] Module.Dual k X.obj :=
  (X.coaction.dualOf s hs hc).underlyingEquiv

theorem dualOfEquiv_colinear : IsColinear (dualOf X s hs hc).coaction
    (X.coaction.dualOf s hs hc) (dualOfEquiv X s hs hc).toLinearMap :=
  underlying_colinear _

end

variable [HopfAlgebra k H] (X : FiniteRightComodule k H)

/-- EGNO's left dual uses the antipode itself and requires no inverse. -/
def dual : FiniteRightComodule k H :=
  dualOf X (antipode k) (LinearMap.congr_fun comul_antipode_reverse) counit_antipode

/-- The underlying vector space of the left dual in the convention of EGNO. -/
def dualEquiv : (dual X).obj ≃ₗ[k] Module.Dual k X.obj :=
  dualOfEquiv X (antipode k) (LinearMap.congr_fun comul_antipode_reverse) counit_antipode

theorem dualEquiv_colinear : IsColinear (dual X).coaction
    (X.coaction.dualOf (antipode k) (LinearMap.congr_fun comul_antipode_reverse) counit_antipode)
    (dualEquiv X).toLinearMap :=
  underlying_colinear _

end CatLib.FiniteRightComodule
