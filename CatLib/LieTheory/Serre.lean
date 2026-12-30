/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted from quantum-topology cc485809,
Other/Proofs/Lemmas/Algebra/Lie/Serre/Lift, for R922.
-/
module

public import Mathlib.Algebra.Lie.SerreConstruction

/-! # Lifting a Serre family to a Lie algebra homomorphism -/

@[expose] public section
noncomputable section
namespace CatLib.Serre

open CartanMatrix LieSubmodule

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] (A : Matrix I I ℤ)

/-- The image of a generator in the Lie algebra of `A`. -/
def gen (x : Generators I) : Matrix.ToLieAlgebra k A :=
  LieSubmodule.Quotient.mk (N := Relations.toIdeal k A) (FreeLieAlgebra.of k x)

/-- The quotient map from the free Lie algebra. -/
def mkHom : FreeLieAlgebra k (Generators I) →ₗ⁅k⁆ Matrix.ToLieAlgebra k A :=
  { (Relations.toIdeal k A).toSubmodule.mkQ with map_lie' := fun {_ _} => rfl }

/-- The generator `h_i`. -/
abbrev genH (i : I) : Matrix.ToLieAlgebra k A := gen k A (.H i)

/-- The generator `e_i`. -/
abbrev genE (i : I) : Matrix.ToLieAlgebra k A := gen k A (.E i)

/-- The generator `f_i`. -/
abbrev genF (i : I) : Matrix.ToLieAlgebra k A := gen k A (.F i)

/-- The quotient map is surjective. -/
theorem mkHom_surjective : Function.Surjective (mkHom k A) := Submodule.mkQ_surjective _

variable {k A}

variable {L : Type*} [LieRing L] [LieAlgebra k L]

variable (A L) in
/-- Serre's relations of `A` for families `H`, `E`, `F` in a Lie algebra. -/
structure IsSerreFamily (H E F : I → L) : Prop where
  lie_H_H : ∀ i j, ⁅H i, H j⁆ = 0
  lie_E_F_self : ∀ i, ⁅E i, F i⁆ = H i
  lie_E_F_ne : ∀ i j, i ≠ j → ⁅E i, F j⁆ = 0
  lie_H_E : ∀ i j, ⁅H i, E j⁆ = A i j • E j
  lie_H_F : ∀ i j, ⁅H i, F j⁆ = -(A i j • F j)
  serre_E : ∀ i j, ((fun y => ⁅E i, y⁆)^[(-A i j).toNat]) ⁅E i, E j⁆ = 0
  serre_F : ∀ i j, ((fun y => ⁅F i, y⁆)^[(-A i j).toNat]) ⁅F i, F j⁆ = 0

/-- A homomorphism commutes with an iterated bracket. -/
theorem map_iterate_lie {L' : Type*} [LieRing L'] [LieAlgebra k L'] (φ : L →ₗ⁅k⁆ L') (x y : L)
    (n : ℕ) : φ ((fun z => ⁅x, z⁆)^[n] y) = (fun z => ⁅φ x, z⁆)^[n] (φ y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', φ.map_lie, ih]

variable {H E F : I → L}

/-- The homomorphism on the free Lie algebra given by a family. -/
def freeLift (H E F : I → L) : FreeLieAlgebra k (Generators I) →ₗ⁅k⁆ L :=
  FreeLieAlgebra.lift k fun
    | .H i => H i
    | .E i => E i
    | .F i => F i

/-- The homomorphism of a Serre family kills the relations. -/
theorem freeLift_eq_zero (h : IsSerreFamily A L H E F) :
    Relations.toIdeal k A ≤ (freeLift (k := k) H E F).ker := by
  refine lieSpan_le.2 fun x hx => LieHom.mem_ker.2 ?_
  simp only [Relations.toSet, Set.mem_union, Set.mem_range, Prod.exists] at hx
  have hlift : ∀ y, freeLift (k := k) H E F (FreeLieAlgebra.of k y) =
      (fun | .H i => H i | .E i => E i | .F i => F i : Generators I → L) y := fun y =>
    FreeLieAlgebra.lift_of_apply _ y
  rcases hx with ((((⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) |
    ⟨i, j, rfl⟩
  · simp [Relations.HH, hlift, h.lie_H_H]
  · rcases eq_or_ne i j with rfl | hij
    · simp [Relations.EF, hlift, h.lie_E_F_self]
    · simp [Relations.EF, hlift, hij, h.lie_E_F_ne i j hij]
  · simp [Relations.HE, hlift, h.lie_H_E, map_zsmul]
  · simp [Relations.HF, hlift, h.lie_H_F, map_zsmul]
  · simp only [Relations.adE, Function.uncurry_apply_pair, Function.comp_apply,
      Module.End.pow_apply]
    rw [show ⇑(LieAlgebra.ad k (FreeLieAlgebra k (Generators I)) (FreeLieAlgebra.of k (.E i))) =
      fun z => ⁅FreeLieAlgebra.of k (Generators.E i), z⁆ from rfl, map_iterate_lie,
      LieHom.map_lie, hlift, hlift]
    exact h.serre_E i j
  · simp only [Relations.adF, Function.uncurry_apply_pair, Function.comp_apply,
      Module.End.pow_apply]
    rw [show ⇑(LieAlgebra.ad k (FreeLieAlgebra k (Generators I)) (FreeLieAlgebra.of k (.F i))) =
      fun z => ⁅FreeLieAlgebra.of k (Generators.F i), z⁆ from rfl, map_iterate_lie,
      LieHom.map_lie, hlift, hlift]
    exact h.serre_F i j

/-- The homomorphism out of Serre's algebra given by a family with Serre's relations. -/
def lift (h : IsSerreFamily A L H E F) : Matrix.ToLieAlgebra k A →ₗ⁅k⁆ L :=
  { (Relations.toIdeal k A).toSubmodule.liftQ
      (freeLift (k := k) H E F).toLinearMap
      fun _ hx => LieHom.mem_ker.1 (freeLift_eq_zero (k := k) h hx) with
    map_lie' := fun {x y} => by
      obtain ⟨a, rfl⟩ := mkHom_surjective k A x
      obtain ⟨b, rfl⟩ := mkHom_surjective k A y
      rw [← LieHom.map_lie]
      exact LieHom.map_lie (freeLift (k := k) H E F) a b }

/-- The values of the lift on the generators. -/
theorem lift_gen (h : IsSerreFamily A L H E F) (i : I) :
    lift (k := k) h (genH k A i) = H i ∧ lift (k := k) h (genE k A i) = E i ∧
      lift (k := k) h (genF k A i) = F i :=
  ⟨FreeLieAlgebra.lift_of_apply _ _, FreeLieAlgebra.lift_of_apply _ _,
    FreeLieAlgebra.lift_of_apply _ _⟩

end CatLib.Serre
