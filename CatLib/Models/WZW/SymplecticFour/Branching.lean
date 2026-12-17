/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:41:09 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.AdjointIso

/-! # The adjoint vacuum branching rule in type C₃

The adjoint conformal embedding formula indexes vacuum summands by the
even-dimensional abelian ideals of the Borel. Here we evaluate the finite
root calculation in that formula and compare the result with the actual
multiplicities of `adjointCarrier`. For the formula see August Bergquist,
[*Clifford BMW Categories and Conformal Embeddings of Types B C and D*](https://arxiv.org/pdf/2611.07221),
Proposition 16.
-/

@[expose] public section
namespace CatLib.WZW.SymplecticFour.Branching

abbrev Coordinates := ℤ × ℤ × ℤ

/-- The nine positive roots `2eᵢ` and `eᵢ ± eⱼ` with `i < j`. -/
def positive : List Coordinates :=
  [(2,0,0), (0,2,0), (0,0,2), (1,1,0), (1,0,1), (0,1,1),
    (1,-1,0), (1,0,-1), (0,1,-1)]

/-- Closure under bracket with the positive root spaces and vanishing of
all brackets between the chosen root spaces. -/
def abelianIdeal (I : List Coordinates) : Bool :=
  I.all fun a =>
    (positive.all fun b => !(positive.contains (a + b)) || I.contains (a + b)) &&
    (I.all fun b => !(positive.contains (a + b)))

/-- Convert a weight in the orthogonal basis to the three Dynkin labels. -/
def dynkin (v : Coordinates) : Coordinates := (v.1 - v.2.1, v.2.1 - v.2.2, v.2.2)

def vacuum : List Coordinates :=
  ((positive.sublists.filter fun I => I.length % 2 == 0 && abelianIdeal I).map
    fun I => dynkin I.sum)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Each of the four summands appears once. -/
theorem vacuum_eq : vacuum = [(0,0,0), (2,1,0), (1,2,1), (0,0,4)] := by
  decide +kernel

/-- Coordinates of a label of the actual quantum-group category. -/
def coordinates (a : Label) : Coordinates := (a.val 0, a.val 1, a.val 2)

theorem vacuum_count (a : Label) : vacuum.count (coordinates a) =
    if a = empty ∨ a = rectangle ∨ a = adjointWeight ∨ a = adjointComplement then 1 else 0 := by
  rw [vacuum_eq]
  exact (show ∀ i : Label, ([(0,0,0), (2,1,0), (1,2,1), (0,0,4)] : List Coordinates).count
    (coordinates i) = if i = empty ∨ i = rectangle ∨ i = adjointWeight ∨ i = adjointComplement
    then 1 else 0 by decide +kernel) a

open CategoryTheory

/-- The root-sum formula computes the multiplicities of the branching object. -/
theorem multiplicity (a : Label) :
    Module.finrank ℂ ((labels a).rep ⟶ adjointCarrier) = vacuum.count (coordinates a) :=
  (adjointCarrier_finrank a).trans (vacuum_count a).symm

/-- Recognition of the vacuum object from the abelian ideal formula. -/
theorem iso_of_branching (A : S) (h : ∀ a : Label, Module.finrank ℂ ((labels a).rep ⟶ A) =
    vacuum.count (coordinates a)) : Nonempty (A ≅ adjointCarrier) :=
  iso_adjointCarrier_of_finrank A fun i => (h i).trans (vacuum_count i)

/-- Transport between the vacuum restriction description and algebra
structures on the explicit four-term biproduct. -/
theorem etale_on_carrier_iff :
    (∃ (_ : MonObj adjointCarrier), IsConnectedEtaleAlgebraObject ℂ adjointCarrier) ↔
    ∃ (A : S) (_ : MonObj A), IsConnectedEtaleAlgebraObject ℂ A ∧
      ∀ a : Label, Module.finrank ℂ ((labels a).rep ⟶ A) = vacuum.count (coordinates a) := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨adjointCarrier, m, h, multiplicity⟩
  · rintro ⟨A,m,h,branch⟩
    obtain ⟨e⟩ := iso_of_branching A branch
    let := MonObj.ofIso e
    exact ⟨_, h.of_iso e⟩

end CatLib.WZW.SymplecticFour.Branching
