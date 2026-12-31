/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:47:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedSplitting
public import CatLib.FusionCategory.Frobenius.CocycleTransport

/-! # The unit-circle part of first cohomology vanishes -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Spectrum Pencil
variable {n a b c d e i j r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
  {D : Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
  {ρ : Representation ℂ (GroupOf r n) V}

open Family
variable [FiniteDimensional ℂ V] {H : Type} [AddCommGroup H] [Module ℂ H]
    [FiniteDimensional ℂ H] {B : H →ₗ[ℂ] adicCocycles κ.toRingHom ρ} {A : End ℂ H}

theorem Testing.principal (t : Testing κ p r n D f σ) (hr : 0 < r) (q : D.GoodPrime p)
    (ne : ℓ ≠ p) (l : PlaceContinuous κ.toRingHom ρ) (av : Avoids κ p ρ)
    (h : radial U = 1) (e : ∀ g, U * ρ g = ρ (σ g) * U)
    (b : Family.Equivariant B σ U A) (s : radial A = 1) (z : H) :
    ∃ v : V, ∀ g, ρ g v + Family.value B g z = v := by
  have c := Family.cont B l
  have hp := (Nat.coprime_primes Fact.out q.1).mpr ne
  have a := D.suitable_of_primary q c (Family.primary B hp l av)
  exact Family.principal B
    (t.pure_splitting hr c a (block_radial h s) (b.block e)) z

/-- A family of representatives surjecting onto cohomology. Its parameter
operator has no unit-circle weights, including generalized weights. -/
structure Presents (B : H →ₗ[ℂ] adicCocycles κ.toRingHom ρ)
    (σ : GroupOf r n →ₜ* GroupOf r n) (U : End ℂ V) (A : End ℂ H) : Prop where
  moves : Family.Equivariant B σ U A
  unit : IsUnit A
  separated : Surjective (Spectrum.diff A)
  covers : ∀ z : adicCocycles κ.toRingHom ρ,
    ∃ (y : H) (v : V), ∀ g, ρ g v + adicCocycles.eval g z = v + Family.value B g y

theorem Testing.present (t : Testing κ p r n D f σ) (hr : 0 < r) (q : D.GoodPrime p)
    (ne : ℓ ≠ p) (l : PlaceContinuous κ.toRingHom ρ) (av : Avoids κ p ρ)
    (h : radial U = 1) (e : ∀ g, U * ρ g = ρ (σ g) * U)
    (E : H ≃ₗ[ℂ] adicCocycles κ.toRingHom ρ) :
    ∃ A : End ℂ H, Presents (E.toLinearMap.comp (Spectrum.outside A).subtype) σ U (outer A) := by
  obtain ⟨A,au,b⟩ := Family.on_space E (Chart.unit (pure_det h)) e t.onto
  refine ⟨A,b.outside,outer_unit au,outer_diff A,?_⟩
  intro z
  obtain ⟨k,y,hz⟩ := parts A (E.symm z)
  obtain ⟨v,m⟩ := t.principal hr q ne l av h e b.inside (inner_radial A) k
  refine ⟨y,v,fun g => ?_⟩
  have d : z = E k.val + E y.val := by rw [← map_add,hz,E.apply_symm_apply]
  rw [d,map_add,← add_assoc]
  exact congrArg (· + adicCocycles.eval g (E y.val)) (m g)

theorem ordered_fg (r n : ℕ) : Group.FG (Sphere.Ordered r n) := by
  let b (p : Fin (n+1) × Fin (n+1)) := meridian r n p.1 p.2
  refine Group.fg_iff.mpr ⟨range b,meridians _ ?_,finite_range _⟩
  intro i j ij jn
  exact Subgroup.subset_closure ⟨(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩

theorem space_finite : FiniteDimensional ℂ (adicCocycles κ.toRingHom ρ) := by
  have := ordered_fg r n
  exact adicCocycles.finite_of_dense (incl_dense (Sphere.Ordered r n))

end Association

end CatLib.Frobenius.Growth
