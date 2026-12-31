/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:05:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.EvaluationEquations
public import CatLib.FusionCategory.Frobenius.ClosedResidues

/-! # Fixed parameters in a limit of points over finite fields

The coefficient Frobenius need only eventually fix the value of
each integral element, with no uniformity in this element. It then
fixes an algebraically closed field containing all limit coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Filter
variable {T I D B K : Type} [Field K] {u : Ultrafilter T}
local notation "Ω" => Germ (u : Filter T) K
local notation "π₀" => Germ.coeRingHom (R := K) (u : Filter T)

variable {R F : Type} [CommRing R] [Field F] [Algebra R F] [IsAlgClosed F]
    [IsAlgClosed K]

theorem parameters {h : T → K →+* K} (y : T → integralClosure R F →+* K)
    (fix : ∀ z, ∀ᶠ t in (u : Filter T), h t (y t z) = y t z) :
    ∃ A : Subfield Ω, IsAlgClosed A ∧
      (∀ z, π₀ (fun t => y t z) ∈ A) ∧ ∀ x ∈ A, lift h x = x := by
  have : IsAlgClosed Ω := closed
  let e := (π₀).comp (RingHom.pi y)
  obtain ⟨A,c,m,f⟩ := closed_image e
  exact ⟨A,c,m,f _ (fun z => Germ.coe_eq.mpr (fix z))⟩

variable {p : ℕ} [Fact p.Prime] [CharP K p]
    [Finite D] [Finite I] [Finite B]

/-- The parameters can be arbitrary algebraic functions of the limit
point. For example one can use the roots of a varying branch divisor. -/
theorem uniform_of_parameters {h : T → K →+* K} (A : Subfield Ω)
    (closedA : IsAlgClosed A) (fix : ∀ x ∈ A, lift h x = x)
    {a : T → B → I → K} (m : ∀ b i, π₀ (fun t => a t b i) ∈ A)
    (r : D → B → Fin p → D) :
    ∀ᶠ t in (u : Filter T), ∀ U, Equations p r (a t) U → ∀ d, Preserves (U d) (h t) :=
  uniform (L := A) (fun b i => ⟨⟨_,m b i⟩,rfl⟩) (fun x => fix x x.property) r

end CatLib.Frobenius.External.Companion.Evaluation
