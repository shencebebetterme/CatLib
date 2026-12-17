/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:15:30 +08:00
-/
module

public import CatLib.Modular.WZW.DiagonalCoefficient

/-! # A diagonal multiplicity bound by a joint kernel

The map on highest left coefficients embeds Hom(A, A ⊗ B) into the
zero-weight space of B. Its image is killed by all simple raising
operators where the Dynkin coordinate of A is zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory MonoidalCategory Module QuantumGroup QuantumGroup.Lusztig DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {t : DynkinType} {k : ℕ} (hk : 1 ≤ k) (a b : Weight t k)
local notation "X" => a.alcoveModule
local notation "Y" => b.alcoveModule
local notation "T" => WeightModule.tensor (X) (Y)
local notation "H" => a.integrableModule ⟶ a.integrableModule ⊗ b.integrableModule
local notation "D" => t.quantumDatum k

private theorem raise_top_coord {u : (X).Index} (hu : (X).p.degree u = a.degree)
    (i : Fin t.rank) (hi : a.val i = 0) (x : (X).obj.V) :
    (X).p.basis.repr ((X).obj.ρ (dp (D) .pos i 1) x) u = 0 := by
  have e := (X).p.proj_repr a.degree ((X).obj.ρ (dp (D) .pos i 1) x) u
  have hd : displacement (D) .pos i 1 = t.cartan i := by
    ext j
    simp [displacement]
    rfl
  rw [ite_eq_left hu, WeightModule.proj_dp, hd, a.proj_below_top_zero i hi, map_zero,
    map_zero, Finsupp.zero_apply] at e
  exact e.symm

include hk in
/-- The diagonal highest coefficient is detected inside the common kernels
of raising operators on the zero-weight space of the second factor. -/
theorem diagonal_embedding :
    ∃ L : (H) →ₗ[ℂ] (Y).obj.V, Function.Injective L ∧
      (∀ f, (Y).p.proj 0 (L f) = L f) ∧
      ∀ i, a.val i = 0 → ∀ f, (Y).obj.ρ (dp (D) .pos i 1) (L f) = 0 := by
  obtain ⟨u,hu⟩ : ∃ u, (X).p.basis.repr a.alcoveVector u ≠ 0 := by
    by_contra! h
    exact a.alcoveVector_highest.ne_zero ((X).p.basis.repr.injective (by ext i; simp [h]))
  have du : (X).p.degree u = a.degree := a.alcoveVector_highest.support u hu
  let A : (H) →ₗ[ℂ] (T).obj.V := {
    toFun := fun f => f.hom.val.hom.hom a.alcoveVector
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let L := leftCoeff (X) (Y) u ∘ₗ A
  refine ⟨L, ?_, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero L).mpr fun f h => ?_
    by_contra hn
    let c : Weight t (k+1) := ⟨a.val,Nat.le_succ_of_le a.property⟩
    obtain ⟨j,_,z,hz,e⟩ := highest_component hk a b c f hn
    have q := leftCoeff_repr (X) (Y) u (A f) j
    change (Y).p.basis.repr (L f) j =
      (X).p.basis.repr (rightCoeff (X) (Y) (tensorTop hk a b c f) j) u at q
    rw [h, map_zero, Finsupp.zero_apply, e, map_smul, Finsupp.smul_apply, smul_eq_mul] at q
    exact mul_ne_zero hz hu q.symm
  · intro f
    apply leftCoeff_zero_degree
    rw [du]
    exact (proj_map f a.degree a.alcoveVector).trans
      (congrArg f.hom.val.hom.hom a.alcoveVector_highest.proj)
  · intro i hi f
    have h : (T).obj.ρ (dp (D) .pos i 1) (A f) = 0 := by
      exact (f.hom.val.comm (dp (D) .pos i 1) a.alcoveVector).symm.trans
        ((congrArg f.hom.val.hom.hom (a.alcoveVector_highest.killed i 1 (by decide))).trans
          (map_zero _))
    rw [show L f = leftCoeff (X) (Y) u (A f) from rfl,
      ← leftCoeff_raise (X) (Y) u i (a.raise_top_coord du i hi), h, map_zero]

end CatLib.WZW.Weight
