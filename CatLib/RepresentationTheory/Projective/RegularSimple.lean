/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:38:00 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.RegularAction

/-! # Simplicity of the regular module with its function action (EGNO 7.12.24)

Delta functions isolate the homogeneous coordinates. A nonzero module map
out of the regular representation cannot kill a single basis vector, since
the projective group action permutes their lines transitively. Its kernel
is thus zero, in any characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open FiniteGroupRepresentations TannakaDuality.FiniteGroup
open scoped TensorProduct MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {L : Subgroup G}
    {ψ : L → L → kˣ} (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) L ψ) (h1 : ψ 1 1 = 1)

local notation "T" => TwistedGroupAlgebra hψ h1
local notation "B" => basis hψ h1
local notation "FunG" => Mon.X (functionAlgebra k G)

local notation "R" => regular hψ h1
local notation "F" => leftActionMonad (ProjectiveRep ψ) (FunG)

open scoped Classical in
/-- The delta function of a subgroup element projects onto its basis line. -/
theorem regularWeight_delta (i : L) (z : T) :
    regularWeight hψ h1 (fun g => if g = i.val then 1 else 0) z =
      (B).repr z i • B i := by
  suffices e : regularWeight hψ h1 (fun g => if g = i.val then 1 else 0) =
      ((B).coord i).smulRight (B i) from LinearMap.congr_fun e z
  apply (B).ext
  intro j
  by_cases h : j = i
  · subst j
    simp
  · have ne : j.val ≠ i.val := fun e => h (Subtype.ext e)
    simp [ne, Ne.symm h]

/-- The function action makes the regular twisted representation simple as
a module object, independently of semisimplicity of the twisted algebra. -/
theorem regular_simple :
    letI := abelian hψ h1
    letI := linearModuleCategory hψ h1
    Simple (R) := by
  classical
  let := abelian hψ h1
  let := linearModuleCategory hψ h1
  let := (actionLeft_exact (M := ProjectiveRep ψ) (FunG)).2
  apply simple_of_cosimple
  intro X f epi
  constructor
  · intro iso zero
    have eq := (IsZero.iff_id_eq_zero _).mp (IsZero.of_mono_eq_zero f zero)
    exact (B).ne_zero 1 (congrArg (fun t => t.f.hom.hom (B 1)) eq)
  · intro nz
    have nonzero (i : L) : f.f.hom.hom (B i) ≠ 0 := by
      intro zero
      have one : f.f.hom.hom (1 : T) = 0 := by
        apply (X.A.ρ_bijective i).injective
        rw [← f.f.comm, map_zero]
        change f.f.hom.hom (B i * 1) = 0
        rwa [mul_one]
      apply nz
      apply Monad.Algebra.Hom.ext
      apply hom_ext
      apply ModuleCat.hom_ext
      apply (B).ext
      intro j
      have hj := f.f.comm j (1 : T)
      change f.f.hom.hom (B j * 1) = X.A.ρ j (f.f.hom.hom (1 : T)) at hj
      rw [mul_one, one, map_zero] at hj
      exact hj
    have inj : Function.Injective f.f.hom.hom := by
      apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      apply (B).repr.injective
      ext i
      let δ : G → k := fun g => if g = i.val then 1 else 0
      have eq := congrArg (fun a => a.hom.hom (δ ⊗ₜ[k] z)) f.h
      change X.a.hom.hom (δ ⊗ₜ[k] f.f.hom.hom z) =
        f.f.hom.hom (regularWeight hψ h1 δ z) at eq
      rw [hz, TensorProduct.tmul_zero, map_zero, regularWeight_delta, map_smul] at eq
      change (B).repr z i = (B).repr (0 : T) i
      rw [(B).repr.map_zero, Finsupp.zero_apply]
      exact (smul_eq_zero.mp eq.symm).resolve_right (nonzero i)
    let U := (F).forget ⋙ forget ψ
    have : Mono f := U.mono_of_mono_map ((ModuleCat.mono_iff_injective _).mpr inj)
    exact isIso_of_mono_of_epi f

end CatLib.ProjectiveRep
