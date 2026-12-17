/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:58:48 +08:00
-/
module

public import CatLib.RepresentationTheory.ChevalleyLieDescent
public import CatLib.RepresentationTheory.FiniteOrbitProjection
public import CatLib.RepresentationTheory.NormalizedLieAction
public import CatLib.RepresentationTheory.TangentOrbit
public import CatLib.RepresentationTheory.TensorStabilizer

/-! # Chevalley's theorem for arbitrary groups (EGNO 4.12.1)

Fix a subrepresentation U of the tensor product. Its infinitesimal
stabilizer L is normalized by the group, so both simple factors restrict
to semisimple Lie modules. Chevalley's Lie algebra theorem gives an
L-equivariant projection onto U. Differentiating matrix coefficients
shows this projection has finite orbit. Averaging over that orbit yields
the required group-equivariant splitting.
-/

@[expose] public section
namespace CatLib.RepresentationTheory
open FunctionTangent
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k G V W : Type*} [Field k] [CharZero k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsIrreducible] [σ.IsIrreducible]

/-- Chevalley's theorem for arbitrary groups over any characteristic-zero field. -/
theorem chevalley_group : (ρ.tprod σ).IsSemisimpleRepresentation := by
  constructor
  intro U
  let L := tensorStabilizer U.toSubmodule
  let f := (LieHom.fst k (Module.End k V) (Module.End k W)).comp L.incl
  let g := (LieHom.snd k (Module.End k V) (Module.End k W)).comp L.incl
  let := LieRingModule.compLieHom V f
  let := LieModule.compLieHom V f
  let := LieRingModule.compLieHom W g
  let := LieModule.compLieHom W g
  -- Each factor restricts to a semisimple module by invariance of its socle.
  have : ComplementedLattice (LieSubmodule k L V) := by
    apply semisimple_of_normalized_action ρ
    intro s a
    refine ⟨tensorStabilizer.conjugate ρ σ U s a, fun v => ?_⟩
    change ρ s (a.val.1 v) = ρ s (a.val.1 (ρ s⁻¹ (ρ s v)))
    rw [Representation.inv_self_apply]
  have : ComplementedLattice (LieSubmodule k L W) := by
    apply semisimple_of_normalized_action σ
    intro s a
    refine ⟨tensorStabilizer.conjugate ρ σ U s a, fun w => ?_⟩
    change σ s (a.val.2 w) = σ s (a.val.2 (σ s⁻¹ (σ s w)))
    rw [Representation.inv_self_apply]
  have := chevalley_lie_of_semisimple k L V W
  have act (a : L) (z : V ⊗[k] W) : ⁅a,z⁆ = tensorLie a.val z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [lie_add, hx, hy, map_add]
    | tmul v w => rw [TensorProduct.LieModule.lie_tmul_right, tensorLie_tmul]; rfl
  let T : LieSubmodule k L (V ⊗[k] W) :=
    { toSubmodule := U.toSubmodule
      lie_mem := by
        intro a z hz
        rw [act]
        exact a.property z hz }
  -- Project along an invariant complement, then average the finite orbit.
  obtain ⟨N,hN⟩ := exists_isCompl T
  have hc := LieSubmodule.isCompl_toSubmodule.mpr hN
  let p := T.toSubmodule.projection N.toSubmodule hc
  refine exists_complement_of_finite_orbit _ U p (Submodule.projection_apply_mem hc)
    (fun _ hz => Submodule.projection_apply_of_mem_left hc hz) ?_
  apply finite_conjugates_of_commute
  intro K _ _ t l z
  let a : L := tensorStabilizer.differential ρ σ U t l
  have e (x : V ⊗[k] W) : ⁅a,x⁆ = action (ρ.tprod σ) t l x :=
    (act a x).trans (LinearMap.congr_fun (tensorLie_action ρ σ t l) x)
  rw [← e, ← e]
  exact (LieTheory.projection_lie k L _ hN a z).symm

end CatLib.RepresentationTheory
