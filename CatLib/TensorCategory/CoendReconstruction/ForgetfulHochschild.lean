/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:21:41 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.HochschildEntries
public import CatLib.CategoryTheory.Homological.AugmentedHochschild
public import CatLib.CategoryTheory.Homological.ModuleTransport

/-! # The Hochschild model for the forgetful functor on comodules

The comparison first puts the Hochschild differential on natural
endomorphisms of the tensor fibers. Its evaluation on matrix entries
identifies it with the Davydov–Yetter faces. Universe lifting accounts
for the size of the category of all finite-dimensional comodules.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule.Hochschild
open CategoryTheory Limits MonoidalCategory MatrixCoefficient
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H]

local notation "U" => forget k H
local notation "A" => AugmentedHochschild.algebraObject k H
local notation "M" => AugmentedHochschild.trivialBimodule k H (Bialgebra.counitAlgHom k H)
local notation "K" => AugmentedHochschild.complex k H (Bialgebra.counitAlgHom k H)

/-- Cochains are endomorphisms of the actual n-variable fiber, including n=0. -/
abbrev term (n : ℕ) : ModuleCat.{u+1} k := ModuleCat.of k (End (tensorFiber (U) n))

/-- The linear comparison on cochain spaces, from Hochschild to natural endomorphisms. -/
def comparison (n : ℕ) : (K).X n ≃ₗ[k] term k H n :=
  AugmentedHochschild.functional k H _ n ≪≫ₗ (cochainsEquiv k H n).symm

/-- Write the bar differential on Hochschild cochains before changing universes. -/
abbrev barD (n : ℕ) : (K).X n ⟶ (K).X (n+1) :=
  ModuleCat.ofHom (InternalHochschild.differential (A) k (M) n)

theorem barD_sq (n : ℕ) : barD k H n ≫ barD k H (n+1) = 0 := by
  ext f
  exact InternalHochschild.differential_sq (A) k (M) n f

/-- Differential transported to endomorphisms of tensor fibers. -/
abbrev d (n : ℕ) := ModuleTransport.differential.{u+1,u} (V := term k H) (barD k H)
  (comparison k H) n

abbrev complex := ModuleTransport.complex.{u+1,u} (V := term k H) (barD k H) (barD_sq k H)
  (comparison k H)

/-- Isomorphism of cochain complexes, including the degree-zero term. -/
def comparisonIso : ((ModuleCat.uliftFunctor.{u+1,u} k).mapHomologicalComplex _).obj (K) ≅
    complex k H :=
  ModuleTransport.iso.{u+1,u} (V := term k H) (barD k H) (barD_sq k H) (comparison k H)

/-- The corresponding isomorphism from ordinary Hochschild cohomology with
the counit bimodule to the cohomology of natural cochains. -/
def cohomologyEquiv (n : ℕ) : (K).homology n ≃ₗ[k] (complex k H).homology n :=
  ModuleTransport.homologyEquiv.{u+1,u} (V := term k H) (barD k H) (barD_sq k H)
    (comparison k H) n

end CatLib.FiniteRightComodule.Hochschild
