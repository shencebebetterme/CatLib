/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:42:46 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.FromQuasiHopf

/-! # Recovering a semisimple quasi-Hopf algebra from the equations -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.Quasi
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k H : Type*} [Field k] [Ring H] [Algebra k H]
open QuasiBialgebra

namespace Data.Laws

variable {d : Data k H} (h : d.Laws)

/-- Reconstruct the quasi-bialgebra on the given algebra. -/
def quasi : QuasiBialgebra k H where
  delta := AlgHom.ofLinearMap d.delta h.delta_one h.delta_mul
  counit := AlgHom.ofLinearMap d.counit h.counit_one h.counit_mul
  associator := ⟨d.phi,d.invPhi,h.phi_inv,h.inv_phi⟩
  quasi_coassoc := h.quasi_coassoc
  pentagon := h.pentagon
  counit_left := h.counit_left
  counit_right := h.counit_right
  normalized := h.normalized

def anti : H →ₐ[k] Hᵐᵒᵖ :=
  AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv k).toLinearMap.comp d.antipode)
    (congrArg MulOpposite.op h.antipode_one)
    (fun x y => congrArg MulOpposite.op (h.antipode_mul x y))

def evaluation : QuasiAntipode h.quasi where
  S := h.anti
  α := d.alpha
  β := d.beta
  eval_identity := h.eval_identity
  coeval_identity := h.coeval_identity
  triangle := h.triangle
  triangle_inv := h.triangle_inv

theorem isQuasiHopf : h.quasi.IsQuasiHopf := by
  have s : Bijective d.antipode :=
    ⟨LeftInverse.injective (g := d.inverse) h.inverse_left,
      RightInverse.surjective (g := d.inverse) h.inverse_right⟩
  exact ⟨h.evaluation,(MulOpposite.opLinearEquiv k).bijective.comp s⟩

include h in
theorem semisimple [FiniteDimensional k H] : IsSemisimpleRing H := by
  have n : h.quasi.counit d.integral = 1 := h.normalized_integral
  have v : d.integral ≠ 0 := fun e => zero_ne_one (by simpa only [e,map_zero] using n)
  exact (h.isQuasiHopf.semisimple_iff_counit_ne_zero (t := d.integral) h.invariant v).mpr
    (n.symm ▸ one_ne_zero)

end Data.Laws

end CatLib.ScalarDescent.Quasi
