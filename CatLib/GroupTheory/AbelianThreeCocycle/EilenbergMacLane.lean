/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The diagonal of abelian 3-cocycles and quadratic forms.
-/
public import CatLib.GroupTheory.AbelianTraceGeneral

@[expose] public section
/-! # The diagonal trace for arbitrary presentations of the two subgroups -/

namespace CatLib.AbelianThreeCocycle
variable {A M : Type*} [CommGroup A] [CommGroup M]

/-- Changing the presentations of coboundaries and quadratic forms
preserves the trace equivalence and its value on every cocycle. -/
theorem exists_mulEquiv_diag (hdiv : ∀ (x : M) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x)
    (B : Subgroup (cocycles A M)) (hB : ∀ ζ, ζ ∈ B ↔ ∀ a, ζ.1.2 a a = 1)
    (Q : Subgroup (A → M))
    (hQ : ∀ q, q ∈ Q ↔ (∀ a, q a⁻¹ = q a) ∧ ∀ a b d, q (a * b * d) / (q (a * b) * q d) =
      q (a * d) / (q a * q d) * (q (b * d) / (q b * q d))) :
    ∃ f : cocycles A M ⧸ B ≃* Q,
      ∀ ζ a, (f (QuotientGroup.mk ζ)).1 a = ζ.1.2 a a := by
  have hb : B = (boundary A M).range := by
    ext ζ
    exact (hB ζ).trans (exists_boundary_iff ζ).symm
  have hq : Q = quadraticForms A M := Subgroup.ext fun q => hQ q
  subst B Q
  exact ⟨traceEquivOfDivisible A hdiv, fun _ _ => rfl⟩

end CatLib.AbelianThreeCocycle
