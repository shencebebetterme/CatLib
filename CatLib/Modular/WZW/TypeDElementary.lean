/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:37:44 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDKernel
public import CatLib.Modular.WZW.TypeDOrbit
public import CatLib.Modular.WZW.SignedLetters

/-! # Type D exterior polynomials as signed subset sums -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
local notation "T" => DynkinType.D n hn
local notation "J" => Bool × Fin n

def signedLetters : SignedLetters (T) n where
  step := step
  neg _ := rfl
  perm := step_permutation hn

/-- Weight of a subset of the signed letters. Opposite letters cancel. -/
def subsetWeight (s : Finset (J)) : (T).levelForm.lattice :=
  (signedLetters hn).subsetWeight s

theorem subsetWeight_coords (s : Finset (J)) :
    (T).dynkinCoordinates (subsetWeight hn s) = ∑ j ∈ s, step j :=
  (signedLetters hn).subsetWeight_coords s

theorem subsetWeight_orbit (w : (T).WeylGroup) :
    ∃ e : Equiv.Perm (J), ∀ s : Finset (J),
      (T).onLattice w (subsetWeight hn s) = subsetWeight hn (s.map e.toEmbedding) :=
  (signedLetters hn).subsetWeight_orbit w

theorem elementary_eq (b : Fin n → ℕ) (r : ℕ) :
    elementary hn k b r = ∑ s ∈ powersetCard r (univ : Finset (J)),
      (T).probePhase k b (subsetWeight hn s) :=
  (signedLetters hn).elementary_eq k b r

theorem elementary_weyl (b : Fin n → ℕ) (r : ℕ) (w : (T).WeylGroup) :
    ∑ s ∈ powersetCard r (univ : Finset (J)),
      (T).probePhase k b ((T).onLattice w (subsetWeight hn s)) = elementary hn k b r :=
  (signedLetters hn).elementary_weyl k b r w

end CatLib.WZW.TypeD
