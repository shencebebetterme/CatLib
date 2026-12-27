/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The braiding of the modules of the central Hopf monad.
-/
public import CatLib.TensorCategory.Center.Coend.Bimonad
public import CatLib.TensorCategory.Center.Coend.OfCentralizerRMatrix

@[expose] public section
/-! # The braiding of the modules of the central Hopf monad -/

open CategoryTheory MonoidalCategory CentralMonad

universe v u

namespace CategoryTheory.Centralizer.Structure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {Z : Centralizer C} (s : Z.Structure)

/-- The action of a module as an action of the monad of conjugation coends: unital. -/
theorem algebra_unit (M : s.toMonad.Algebra) : (Z.conjCoend M.A).ι ≫ M.a = 𝟙 M.A :=
  (s.η_app M.A).symm ▸ M.unit

/-- The action of a module as an action of the monad of conjugation coends: associative. -/
theorem algebra_assoc (M : s.toMonad.Algebra) :
    CentralMonad.map Z.conjCoend M.a ≫ M.a = mu Z.conjCoend M.A ≫ M.a := by
  rw [← s.μ_app, ← map_eq]
  exact M.assoc.symm

/-- A morphism of modules commutes with the actions. -/
theorem algebra_hom {M N : s.toMonad.Algebra} (f : M ⟶ N) :
    CentralMonad.map Z.conjCoend f.f ≫ N.a = M.a ≫ f.f := by
  rw [← map_eq]
  exact f.h

/-- The braiding morphism of two modules is that of the monad of conjugation coends. -/
theorem rMatrix_tensorHom_eq (M N : s.toMonad.Algebra) :
    s.rMatrix M.A N.A ≫ (N.a ⊗ₘ M.a) =
      CentralMonad.rMatrix Z.conjCoend M.A N.A ≫ (N.a ⊗ₘ M.a) := by
  rw [rMatrix_eq]
  rfl

open CatLib.Bimonad

/-- The exchange is universal in the first factor and uses the unit in the second. -/
noncomputable def exchange : Exchange s.toMonad where
  app := s.rMatrix
  natural {X X' Y Y'} f g := by
    change _ ≫ s.rMatrix X' Y' = s.rMatrix X Y ≫ (Z.map g ⊗ₘ Z.map f)
    rw [s.rMatrix_eq, s.rMatrix_eq, map_eq, map_eq]
    exact rMatrix_naturality Z.conjCoend f g

/-- The action of the exchange is the half-braiding of the first module. -/
theorem exchange_invertible : s.exchange.Invertible := by
  apply (Exchange.invertible_iff _).mpr
  intro M N
  change IsIso (s.rMatrix M.A N.A ≫ (N.a ⊗ₘ M.a))
  rw [rMatrix_tensorHom_eq]
  exact isIso_rMatrix_action Z.conjCoend M.a N.a (s.algebra_unit M) (s.algebra_assoc M)
    (s.algebra_unit N)

end CategoryTheory.Centralizer.Structure
