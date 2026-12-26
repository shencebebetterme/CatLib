/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Dual vectors for the trace, and the closed network of scalar coupons on one object.
-/
public import Canon.SimplicialComplex.Ordered
public import Mathlib.Basic.Finite.Prod

@[expose] public section
/-! # Dual vectors for the trace and networks of scalar coupons -/

namespace CraneYetter

universe w v u

/-- A complex on finitely many ordered vertices has finitely many ordered triangles. -/
theorem finite_ordTriangle_of_finite {V : Type*} [LinearOrder V] [Finite V]
    (K : PreAbstractSimplicialComplex V) : Finite K.OrdTriangle :=
  Finite.of_injective (fun t : K.OrdTriangle => t.1) fun _ _ h => Subtype.ext h

end CraneYetter
