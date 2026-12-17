/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:05:02 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeRotation

/-! # Rotation through the first node in type A

The product of reflections from the last node down to the first
sends ρ to ρ − (n+1)ω₁. Translation by (k+n+1)ω₁ then sends the
shifted vacuum to the shifted label kω₁.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory QuantumGroup.Lusztig WeightModule.Weyl
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n : ℕ} (hn : 1 ≤ n)
local notation "T" => A n hn
local notation "ι₀" => (Fin.mk 0 hn : Fin n)
local notation "ω" => Equiv.symm (dynkinCoordinates (T)) (Pi.single (ι₀) 1)

private theorem rotation_sequence (m : ℕ) (hm : m ≤ n) :
    ∃ w : (T).WeylGroup, ∀ j : Fin n,
      (T).dynkinCoordinates ((T).onLattice w (T).weylVector) j =
        if j.val + m = n then -(m : ℤ)
        else if j.val + m + 1 = n then (m : ℤ) + 1 else 1 := by
  induction m with
  | zero =>
    refine ⟨1,fun j => ?_⟩
    rw [onLattice_one, show (T).dynkinCoordinates (T).weylVector = fun _ => 1 from
      (T).dynkinCoordinates.apply_symm_apply _]
    simp [ne_of_lt j.isLt]
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    let i : Fin n := ⟨n - (m+1),by omega⟩
    have he : i.val + m + 1 = n := by dsimp [i]; omega
    refine ⟨(T).weylEquiv ((T).wordEval [i]) * w, fun j => ?_⟩
    rw [onLattice_mul, (T).onLattice_word 0, degree_cons, degree_nil]
    change (T).dynkinCoordinates ((T).onLattice w (T).weylVector) j -
      (T).dynkinCoordinates ((T).onLattice w (T).weylVector) i * (T).cartan i j = _
    rw [hw, hw, ite_eq_right (show i.val + m ≠ n by omega), ite_eq_left he]
    simp only [cartan, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Nat.cast_succ]
    split_ifs <;> omega

theorem rotation_A (k : ℕ) :
    ∃ w : (T).WeylGroup, ((T).shiftWeight (Pi.single (ι₀) k)).val =
      w.val (T).weylVector + ((T).shiftedLevel k : ℝ) • (ω).val := by
  obtain ⟨w,hw⟩ := rotation_sequence hn n le_rfl
  let z := (T).onLattice w (T).weylVector
  suffices (T).shiftWeight (Pi.single (ι₀) k) = z + (T).shiftedLevel k • (ω) by
    refine ⟨w, ?_⟩
    rw [this, Submodule.coe_add, Submodule.coe_smul_of_tower, Nat.cast_smul_eq_nsmul]
    rfl
  apply (T).dynkinCoordinates.injective
  ext j
  rw [shiftWeight, Equiv.apply_symm_apply, coordinates_add, Pi.add_apply]
  have hu : (T).dynkinCoordinates ((T).shiftedLevel k • (ω)) j =
      ((T).shiftedLevel k : ℤ) * (Pi.single (ι₀) 1 : Fin n → ℤ) j := by
    apply Int.cast_injective (α := ℝ)
    rw [dynkinCoordinates_apply, Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul ℝ,
      LinearMap.map_smul₂, smul_eq_mul, ← dynkinCoordinates_apply, Equiv.apply_symm_apply,
      Int.cast_mul, Int.cast_natCast]
  unfold z
  rw [hu, hw, shiftedLevel, dualCoxeter_A]
  simp only [Pi.single_apply, Fin.ext_iff]
  split_ifs <;> simp only [mul_zero,mul_one] <;> omega

theorem coweight_A (u : (T).levelForm.lattice) (i : Fin n) :
    ((T).rootPairing ℝ).root' ((T).simpleIndex ℝ i) u ∈ Set.range (Int.cast : ℤ → ℝ) := by
  refine ⟨(T).dynkinCoordinates u i, ?_⟩
  rw [dynkinCoordinates_apply, (T).levelForm.symmetric.eq, levelForm_simple]
  simp [d, lacing]

/-- The simple current reads the central character of any simple highest module. -/
theorem probeValue_rotation_A (k : ℕ) (Z : (T).TypeOneModules k) [Simple Z] (a : Fin n → ℕ)
    {x : Z.obj.obj.V} (hx : GradedHighest a Z.obj x) :
    (T).probeValue k Z (Pi.single (ι₀) k) =
      (T).centralPhase (ω) (fun i => (a i : ℤ)) * (T).probeValue k Z 0 := by
  obtain ⟨w,hw⟩ := rotation_A hn k
  exact (T).probeValue_rotation k Z a _ hx w _ (coweight_A hn _) hw

end CatLib.WZW.DynkinType
