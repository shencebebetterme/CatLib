/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:47:40 +08:00
-/
module

public import CatLib.RepresentationTheory.SpecialUnitaryOrbit
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RepresentationTheory.Intertwining

/-! # Tensor representations cannot be projectively universal

The orbit of a decomposable tensor satisfies the determinantal equations.
One two-by-two minor suffices to rule out special unitary density in any
basis, independently of whether the representations are unitarizable.
-/

@[expose] public section
namespace CatLib
open Matrix Representation Module
open scoped TensorProduct
variable {G V W U : Type*} [Monoid G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup U] [Module ℂ U]

/-- Every representation equivalent to a nontrivial diagonal tensor product
misses a special unitary matrix in the closure of its image, in every basis. -/
theorem exists_specialUnitary_notMem_closure_of_tprod {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} {τ : Representation ℂ G U} (e : (ρ.tprod σ).Equiv τ)
    (hv : 2 ≤ finrank ℂ V) (hw : 2 ≤ finrank ℂ W)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ U) :
    ∃ M ∈ specialUnitaryGroup ι ℂ,
      M ∉ closure (Set.range fun g => LinearMap.toMatrix b b (τ g)) := by
  let a := Module.finBasis ℂ V
  let d := Module.finBasis ℂ W
  let c := a.tensorProduct d
  let i : Fin (finrank ℂ V) := ⟨0, by omega⟩
  let i' : Fin (finrank ℂ V) := ⟨1, by omega⟩
  let j : Fin (finrank ℂ W) := ⟨0, by omega⟩
  let j' : Fin (finrank ℂ W) := ⟨1, by omega⟩
  have h₁ : i ≠ i' := by simp [i, i']
  have h₂ : j ≠ j' := by simp [j, j']
  let l := e.toLinearEquiv
  let f (p) (q) := (c.coord (p, q)).comp l.symm.toLinearMap
  have hx : l (c (i, j)) ≠ 0 := (map_ne_zero_iff l l.injective).mpr (c.ne_zero _)
  have minor (g : G) :
      f i j (τ g (l (c (i, j)))) * f i' j' (τ g (l (c (i, j)))) =
      f i j' (τ g (l (c (i, j)))) * f i' j (τ g (l (c (i, j)))) := by
    have eq : l ((ρ.tprod σ) g (c (i,j))) = τ g (l (c (i,j))) :=
      LinearMap.congr_fun (e.isIntertwining' g) _
    rw [← eq]
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      c, Basis.tensorProduct_apply, tprod_apply, TensorProduct.map_tmul, Basis.coord_apply,
      Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
    ring
  by_contra! h
  have bad := minor_eq_of_specialUnitary_subset_closure b τ h _ _ _ _ hx minor
    (l (c (i,j) + c (i',j')))
  simp [f, Basis.coord_apply, h₁, h₂, h₁.symm, h₂.symm] at bad

end CatLib
