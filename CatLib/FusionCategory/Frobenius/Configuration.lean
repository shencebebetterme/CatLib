/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:59:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SphereGroup
public import CatLib.FusionCategory.Frobenius.Parabolic
public import CatLib.FusionCategory.Frobenius.SpanningLattice

/-! # The remaining arithmetic input for colored configuration spaces

We state the required case of the rigid local system integrality
argument for the fundamental group of a configuration of points in
the complex plane, unordered within each color. This is an open
proposition. It includes the geometric comparison of the specified
disk twists with the local monodromies at infinity.
-/

@[expose] public section
namespace CatLib.Frobenius.Sphere
open ColoredBraid Constituent
set_option backward.isDefEq.respectTransparency false

/-- The rigid local system input, restricted to configuration spaces.
We ask for a finitely generated spanning group in place of a choice
of number field and projective lattice. -/
def ConfigurationIntegrality : Prop :=
  ∀ {I : Type 1} {n : ℕ} (w : Fin n → I)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V), ρ.IsIrreducible →
    (Set.range fun g => LinearMap.det (ρ g)).Finite →
    (∀ g ∈ twists (stabilizer w), ∃ k : ℕ, 0 < k ∧ ρ (g^k) = 1) →
    Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)) → StableSpan ρ

/-- All irreducible-constituent arguments are internal to this reduction.
There is no assumption of a simultaneous integral model for the block. -/
theorem integral_of_parabolic (eg : ConfigurationIntegrality)
    {I : Type 1} {n : ℕ} {w : Fin n → I} {V : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V) (ss : ρ.IsSemisimpleRepresentation)
    (det : ∀ A : Subrepresentation ρ,
      (Set.range fun g => LinearMap.det (A.toRepresentation g)).Finite)
    (period : ∀ g ∈ twists (stabilizer w), ∃ k : ℕ, 0 < k ∧ ρ (g^k) = 1)
    (rigid : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)))
    (g : stabilizer w) {x : ℂ} (hx : Module.End.HasEigenvalue (ρ g) x) : IsIntegral ℤ x := by
  obtain ⟨A,ha,he⟩ := eigenvalue_on_atom ss hx
  have hp : ∀ b ∈ twists (stabilizer w), ∃ k : ℕ, 0 < k ∧ A.toRepresentation (b^k) = 1 := by
    intro b hb
    obtain ⟨k,hk,hp⟩ := period b hb
    refine ⟨k,hk,LinearMap.ext fun v => Subtype.ext ?_⟩
    change ρ (b^k) v.val = v.val
    rw [hp,Module.End.one_apply]
  exact (eg w A.toRepresentation (irreducible_of_atom ha) (det A) hp
    (rigid.constituent ss A)).integral g he

end CatLib.Frobenius.Sphere
