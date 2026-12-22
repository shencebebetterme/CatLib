/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:37:10 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.Comparison
public import CatLib.FusionCategory.LensSpace.Geometry

/-! # Reconstruction from skeletal state sums on lens spaces -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Lens
open CategoryTheory Bicharacter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ]

local instance [LinearOrder A] : Fintype (SimpleClass (Category χ τ)) :=
  SimpleClass.fintype ℂ _

/-- The state sum on the standard lens skeleton. A temporary ordering of
the finite group has no effect on the answer by the comparison formula. -/
def stateSum : ℕ → ℂ :=
  letI : LinearOrder A := linearOrderOfSTO WellOrderingRel
  LensSpace.geometricSum (positive_pivot χ τ).choose

theorem stateSum_eq (j : ℕ) : stateSum χ τ j = value χ τ j := by
  let : LinearOrder A := linearOrderOfSTO WellOrderingRel
  exact (LensSpace.geometricSum_eq (positive_pivot χ τ).choose j).trans (skeletal_eq χ τ j)

theorem order_independent [LinearOrder A] : stateSum χ τ = skeletal χ τ :=
  funext fun j => (stateSum_eq χ τ j).trans (skeletal_eq χ τ j).symm

/-- Theorem 0.3(1) for the disk and sphere contractions. -/
theorem stateSum_odd {j : ℕ} (hj : Odd j) :
    stateSum χ τ j = torsion A j / (2 * (Fintype.card A : ℂ)) :=
  (stateSum_eq χ τ j).trans (odd χ τ hj)

/-- Theorem 0.3(2), including the product skeleton at framing zero. -/
theorem stateSum_even (j : ℕ) :
    stateSum χ τ (2*j) = (torsion A (2*j) + spectrum χ τ j) / (2 * (Fintype.card A : ℂ)) :=
  (stateSum_eq χ τ _).trans (even χ τ j)

variable {χ τ} {ψ : B → B → ℂˣ} {σ : ℂ} [IsParameterPair ψ σ]
    (eq : ∀ j, stateSum χ τ j = stateSum ψ σ j)
include eq

theorem agree_of_stateSum : Agree χ ψ τ σ := fun j =>
  (stateSum_eq χ τ j).symm.trans ((eq j).trans (stateSum_eq ψ σ j))

/-- Theorem 0.1 under the weaker hypothesis of agreement on the lens
skeleta alone. The exceptional powers of four are positive powers. -/
theorem stateSum_reconstruction :
    Fintype.card A = Fintype.card B ∧
    ((¬∃ k : ℕ, 0 < k ∧ Fintype.card A = 4^k) → τ = σ) ∧
    ∀ p : ℕ, p.Prime → Odd p →
      Isometric (Bicharacter.restrict χ (primary A p)) (Bicharacter.restrict ψ (primary B p)) := by
  let h := agree_of_stateSum eq
  exact ⟨h.card,h.sign,fun _ hp ho => h.odd_primary hp ho⟩

/-- Corollary 0.2 for the original parameters. -/
theorem stateSum_odd_order (ho : Odd (Fintype.card A)) : τ = σ ∧ Isometric χ ψ :=
  (agree_of_stateSum eq).odd_order ho

/-- The recovered equivalence of the realized fusion categories. -/
theorem stateSum_equivalence [DecidableEq A] [DecidableEq B] (ho : Odd (Fintype.card A)) :
    ∃ E : Category χ τ ≌ Category ψ σ, Nonempty E.functor.Monoidal ∧ E.functor.Linear ℂ :=
  (agree_of_stateSum eq).equivalence ho

end CatLib.TambaraYamagami.Lens
