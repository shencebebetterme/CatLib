/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties
public import CatLib.FusionCategory.Fermionic.OddLine
public import CatLib.TensorCategory.Existence

/-! # The fusion and symmetric structures on super vector spaces -/

@[expose] public section
namespace CatLib.SVec
open CategoryTheory MonoidalCategory
universe u
variable (k : Type u) [Field k] [CharZero k]

instance : AdmitsFusion k (SVec k) := AdmitsFusion.ofExisting k _

instance : Simple (𝟙_ (SVec k)) := FusionCategory.simpleUnit k

attribute [instance] oddLine_simple

theorem mugerCenter_eq_top : mugerCenter (SVec k) = ⊤ :=
  (mugerCenter_eq_top_iff _).mpr (fun X Y => SymmetricCategory.symmetry X Y)

end CatLib.SVec
