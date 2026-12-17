/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:30:55 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.HallRestriction
public import CatLib.RepresentationTheory.Projective.CosetGrading

/-! # Linear algebra for projective Clifford theory

Choose a simple module for the twisted subgroup algebra. The commutant of
its coinduction has dimension computed by the multiplicity-space formula.
No semisimplicity of the subgroup algebra is assumed.
-/

@[expose] public section
namespace CatLib.ProjectiveRep.Clifford

open Module
attribute [local instance] commutantRing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000

universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- Restrict a simple module for an algebra with a twisted basis to the
projective operators of its basis elements. -/
theorem irreducible_of_basis [Finite G]
    {B : Type*} [Ring B] [Algebra k B] (b : Basis G k B)
    {ψ : G → G → kˣ} (one : b 1 = 1) (prod : ∀ a c, b a * b c = (ψ a c : k) • b (a*c)) :
    ∃ (S : Ideal B) (_ : Nontrivial S) (_ : FiniteDimensional k S) (ρ : G → End k S),
      ρ 1 = 1 ∧ (∀ a c, ρ a * ρ c = (ψ a c : k) • ρ (a*c)) ∧
      ∀ U : Submodule k S, (∀ v ∈ U, ∀ a, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤ := by
  let := Fintype.ofFinite G
  let : FiniteDimensional k B := Module.Finite.of_basis b
  let : Nontrivial B := ⟨0, b 1, (b.ne_zero 1).symm⟩
  let := IsArtinianRing.of_finite k B
  obtain ⟨S, hs⟩ := IsAtomic.exists_atom (Ideal B)
  let : IsSimpleModule B S := isSimpleModule_iff_isAtom.mpr hs
  let α : B →ₐ[k] End k S := Algebra.lsmul k k S
  refine ⟨S, IsSimpleModule.nontrivial B S, inferInstance, fun g => α (b g), ?_, ?_, ?_⟩
  · simp [one]
  · intro a c
    rw [← map_mul, prod, map_smul]
  intro U hU
  by_cases h : U = ⊥
  · exact .inl h
  right
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  apply top_unique
  intro y _
  obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective B nx y
  have e : α a x = y := ha
  rw [← e, ← b.sum_repr a, map_sum, LinearMap.sum_apply]
  apply U.sum_mem
  intro i _
  rw [map_smul, LinearMap.smul_apply]
  exact U.smul_mem _ (hU _ hx i)

variable {ψ : G → G → kˣ}
  (hc : IsActionGroupoidCocycle (1 : G →* Equiv.Perm Unit) (fun _ => ψ))
  (N : Subgroup G)

include hc in
/-- A simple projective module for the restricted multiplier exists. -/
theorem exists_irreducible [Finite N] :
    ∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module k M) (_ : Nontrivial M)
      (_ : FiniteDimensional k M) (ρ : N → End k M),
      ρ 1 = 1 ∧ (∀ a b : N, ρ a * ρ b = (ψ a b : k) • ρ (a*b)) ∧
      ∀ U : Submodule k M, (∀ v ∈ U, ∀ a, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤ := by
  let c := restrictedCochain hc N
  let e : ψ 1 1 = 1 := hc.left_unit () 1
  obtain ⟨S, n, d, ρ, h⟩ := irreducible_of_basis (k := k) (G := N)
    (B := TwistedGroupAlgebra c e) (ψ := fun a b => ψ a b) (basis c e) (basis_one c e) (basis_mul c e)
  exact ⟨S, _, _, n, d, ρ, h⟩

variable [IsAlgClosed k] [Finite G] {N} {M : Type*} [AddCommGroup M] [Module k M]
  [FiniteDimensional k M] (ρ : N → End k M)

/-- Rank and simplicity of the self-intertwiner algebra for the coinduction. -/
theorem coinduced_rank [Nontrivial (coinduced ψ ρ)]
    (hs : IsSimpleRing (TwistedActionAlgebra.algebra _ _ hc)) :
    IsSimpleRing (commutant (coinducedShift ρ hc)) ∧
      Nat.card G * finrank k (commutant (coinducedShift ρ hc)) =
        finrank k (coinduced ψ ρ) * finrank k (coinduced ψ ρ) := by
  let := Fintype.ofFinite G
  let A := TwistedActionAlgebra.algebra _ _ hc
  let b := (TwistedActionAlgebra.basis _ _ hc).reindex
    (show Unit × G ≃ G from ⟨Prod.snd, fun g => ((), g), fun _ => rfl, fun _ => rfl⟩)
  let : FiniteDimensional k A := Module.Finite.of_basis b
  have eq : (fun i => coinducedAction ρ hc (b i)) = coinducedShift ρ hc := by
    funext i
    rw [show b i = TwistedActionAlgebra.basis _ _ hc ((), i) by
      dsimp only [b]; rw [Basis.reindex_apply]; rfl]
    rw [coinducedAction, TwistedActionAlgebra.lift_basis]
  have rank := commutant_rank (k := k) (A := A) (M := coinduced ψ ρ) b (coinducedAction ρ hc)
  rw [eq, finrank_eq_nat_card_basis b] at rank
  exact rank

end CatLib.ProjectiveRep.Clifford
