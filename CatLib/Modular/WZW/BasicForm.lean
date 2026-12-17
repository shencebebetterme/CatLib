/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:38:38 +08:00
-/
module

public import CatLib.Modular.WZW.CorootForm
public import CatLib.LieTheory.RootSystem.InvariantForm
public import CatLib.Modular.WZW.Realisation

/-! # The basic invariant form and its integral weights

Use long roots of squared length two. For a simple root of squared
length `2 dᵢ / D` the corresponding coroot has squared length `2 D / dᵢ`.
The Dynkin coordinates of a weight are its pairings with these coroots.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType

open scoped Classical
variable (t : DynkinType)

instance nonemptyIdx : Nonempty (t.realisation ℝ).idx :=
  ⟨(t.simpleIndex ℝ ⟨0,t.rank_pos⟩).val⟩

/-- Half the squared length of the simple coroot in the basic form. -/
def corootScale (i : Fin t.rank) := t.lacing / t.d i

theorem corootScale_pos (i : Fin t.rank) : 0 < t.corootScale i :=
  Nat.div_pos (Nat.le_of_dvd t.lacing_pos (t.d_dvd_lacing i)) (t.d_pos i)

theorem corootScale_mul (i : Fin t.rank) : t.corootScale i * t.d i = t.lacing :=
  Nat.div_mul_cancel (t.d_dvd_lacing i)

theorem coroot_symmetrizer (i j : Fin t.rank) :
    (t.corootScale i : ℝ) * (t.cartan i j : ℝ) =
      (t.corootScale j : ℝ) * (t.cartan j i : ℝ) := by
  have h : (t.d i : ℝ) * t.cartan j i = (t.d j : ℝ) * t.cartan i j := by
    exact_mod_cast t.cartan_symmetrized i j
  have he (i) : (t.corootScale i : ℝ) * t.d i = t.lacing := by
    exact_mod_cast t.corootScale_mul i
  have hp (i) : (t.d i : ℝ) ≠ 0 := by exact_mod_cast (t.d_pos i).ne'
  apply mul_left_cancel₀ (mul_ne_zero (hp i) (hp j))
  linear_combination (t.d j : ℝ) * (t.cartan i j : ℝ) * he i -
    (t.d i : ℝ) * (t.cartan j i : ℝ) * he j - (t.lacing : ℝ) * h

theorem simple_pairing_real (i j : Fin t.rank) :
    (t.rootPairing ℝ).pairing (t.simpleIndex ℝ i) (t.simpleIndex ℝ j) = (t.cartan i j : ℝ) := by
  rw [← (t.rootPairing ℝ).algebraMap_pairingIn ℤ, t.pairing_simple]
  simp

/-- The basic integral form on the coroot space for every simple Dynkin type. -/
def levelForm : LevelForm (t.rootPairing ℝ) :=
  LevelForm.ofLengths (t.base ℝ) (fun i => t.corootScale ((t.simpleIndex ℝ).symm i))
    (fun _ => t.corootScale_pos _) (by
      intro i j
      obtain ⟨a,rfl⟩ := (t.simpleIndex ℝ).surjective i
      obtain ⟨b,rfl⟩ := (t.simpleIndex ℝ).surjective j
      simp only [Equiv.symm_apply_apply, simple_pairing_real]
      exact t.coroot_symmetrizer a b)

theorem levelForm_simple (i : Fin t.rank) (x : Fin t.rank → ℝ) :
    t.levelForm.form (Pi.single i 1) x =
      (↑(t.lacing / t.d i) : ℝ) * (t.rootPairing ℝ).root' (t.simpleIndex ℝ i) x := by
  have h := LevelForm.fromRows_apply (t.base ℝ)
    (fun j => t.corootScale ((t.simpleIndex ℝ).symm j)) (t.simpleIndex ℝ i) x
  rw [t.simple_coroot, Equiv.symm_apply_apply] at h
  exact h

theorem levelForm_entry (i j : Fin t.rank) :
    t.levelForm.form (Pi.single i 1) (Pi.single j 1) =
      (t.corootScale i : ℝ) * (t.cartan i j : ℝ) := by
  rw [levelForm_simple, ← t.simple_coroot ℝ j, RootPairing.root'_coroot_eq_pairing,
    t.simple_pairing_real]
  rfl

/-- Dynkin coordinates, in the node order of the input type. -/
def dynkinCoordinates : t.levelForm.lattice ≃ (Fin t.rank → ℤ) :=
  (LevelForm.coordinates (t.base ℝ) t.levelForm).trans
    (Equiv.arrowCongr (t.simpleIndex ℝ).symm (Equiv.refl _))

theorem dynkinCoordinates_apply (x : t.levelForm.lattice) (i : Fin t.rank) :
    (t.dynkinCoordinates x i : ℝ) = t.levelForm.form x (Pi.single i 1) := by
  rw [← t.simple_coroot ℝ i]
  exact LevelForm.coordinates_apply (t.base ℝ) t.levelForm x (t.simpleIndex ℝ i)

/-- Positive definiteness in every type, from irreducibility and the
normalization of the first simple coroot. -/
theorem levelForm_pos (x : Fin t.rank → ℝ) (hx : x ≠ 0) : 0 < t.levelForm.form x x := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  let i : Fin t.rank := ⟨0,t.rank_pos⟩
  apply LieTheory.invariantForm_pos t.levelForm.toInvariantForm (t.simpleIndex ℝ i) _ x hx
  change 0 < t.levelForm.form ((t.rootPairing ℝ).coroot (t.simpleIndex ℝ i))
    ((t.rootPairing ℝ).coroot (t.simpleIndex ℝ i))
  rw [t.simple_coroot, levelForm_entry, cartan_diag]
  exact mul_pos (by exact_mod_cast t.corootScale_pos i) (by norm_num)

end CatLib.WZW.DynkinType
