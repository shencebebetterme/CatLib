/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:50:59 +08:00
-/
import CatLib.Modular.WZW.AdjointPhase

open CatLib.WZW DynkinType

example {k : ℕ} (b : Weight .E₈ k) (hb : b.val = Pi.single 7 1) : b.twist ≠ 1 :=
  b.adjoint_twist_ne_one (hb.trans adjointLabel_E₈.symm)

example {k : ℕ} (a b : Weight .E₈ k) (ha : E₈.level a.val = k) (hb : b.val = Pi.single 7 1) :
    (a.twist * b.twist) * (E₈.cartanPhase k a.integralLabel b.integralLabel *
      E₈.cartanPhase k b.integralLabel a.integralLabel) = a.twist :=
  a.adjointPhase b ha (hb.trans adjointLabel_E₈.symm)

#print axioms CatLib.WZW.Weight.adjointPhase
#print axioms CatLib.WZW.Weight.adjoint_twist_ne_one
