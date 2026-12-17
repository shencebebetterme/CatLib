/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:40:04 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDLetter
public import CatLib.Modular.WZW.ProbeRotation

/-! # The vector simple current of type D

Move the first orthogonal coordinate to the penultimate place, flip
the last two signs and undo the moves. This Weyl element sends ρ to
ρ − (2n−2)ω₁, giving the affine rotation by the vector node.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open CategoryTheory DynkinType QuantumGroup.Lusztig WeightModule.Weyl
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {n : ℕ} (hn : 4 ≤ n)
local notation "T" => D n hn
local notation "Z" => Fin.mk 0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn)
local notation "ω" => Equiv.symm (dynkinCoordinates (T)) (eps (Z))

/-- Dynkin coordinates of the list obtained by replacing the first
entry of ρ by r and moving it m places to the right. -/
private def profile (r : ℤ) (m : ℕ) (j : Fin n) : ℤ :=
  if j.val + 1 = m then (n : ℤ) - 1 - m - r
  else if j.val = m ∨ (j.val+1 = n ∧ m+2 = n) then r - ((n : ℤ) - 2 - m)
  else 1

private theorem slide (x : (T).levelForm.lattice) (r : ℤ)
    (e : (T).dynkinCoordinates x = profile r 0) (m : ℕ) (hm : m+2 ≤ n) :
    ∃ w : (T).WeylGroup, (T).dynkinCoordinates ((T).onLattice w x) = profile r m := by
  induction m with
  | zero => exact ⟨1,by rw [onLattice_one,e]⟩
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    let i : Fin n := ⟨m,by omega⟩
    refine ⟨(T).weylEquiv ((T).wordEval [i]) * w, ?_⟩
    rw [onLattice_mul, (T).onLattice_word 0, degree_cons, degree_nil, hw]
    funext j
    change Fin n at j
    change profile r m j - profile r m i * (T).cartan i j = profile r (m+1) j
    simp only [profile, i, cartan, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Nat.cast_succ]
    grind (splits := 20)

private theorem flip (x : (T).levelForm.lattice) (r : ℤ)
    (e : (T).dynkinCoordinates x = profile r (n-2)) :
    ∃ w : (T).WeylGroup, (T).dynkinCoordinates ((T).onLattice w x) = profile (-r) (n-2) := by
  let u : Fin n := ⟨n-1,by omega⟩
  let v : Fin n := ⟨n-2,by omega⟩
  refine ⟨(T).weylEquiv ((T).wordEval [u,v]), ?_⟩
  rw [(T).onLattice_word 0, degree_cons, degree_cons, degree_nil, e]
  funext j
  change Fin n at j
  let f := profile (n := n) r (n-2)
  change f j - f v * (T).cartan v j -
    (f u - f v * (T).cartan v u) * (T).cartan u j = profile (-r) (n-2) j
  have h : ((n-2 : ℕ) : ℤ) = n - (2 : ℤ) := by omega
  simp only [f, profile, u, v, cartan, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, h]
  grind (splits := 20)

theorem rotation (k : ℕ) :
    ∃ w : (T).WeylGroup, ((T).shiftWeight (Pi.single (Z) k)).val =
      w.val (T).weylVector + ((T).shiftedLevel k : ℝ) • (ω).val := by
  let x := (T).shiftWeight (Pi.single (Z) k) - (T).shiftedLevel k • (ω)
  let r : ℤ := n - (1 : ℤ)
  have h : (T).dynkinCoordinates (T).weylVector = profile r 0 := by
    rw [show (T).dynkinCoordinates (T).weylVector = fun _ => 1 from
      (T).dynkinCoordinates.apply_symm_apply _]
    funext j
    change 1 = profile (n := n) r 0 j
    simp [profile,r]
  have hx : (T).dynkinCoordinates x = profile (-r) 0 := by
    funext j
    change Fin n at j
    have hu : (T).dynkinCoordinates ((T).shiftedLevel k • (ω)) j =
        ((T).shiftedLevel k : ℤ) * eps (Z) j := by
      apply Int.cast_injective (α := ℝ)
      rw [dynkinCoordinates_apply, Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul ℝ,
        LinearMap.map_smul₂, smul_eq_mul, ← dynkinCoordinates_apply, Equiv.apply_symm_apply,
        Int.cast_mul, Int.cast_natCast]
    have he := congrFun (congrArg (T).dynkinCoordinates
      (show x + (T).shiftedLevel k • (ω) = (T).shiftWeight (Pi.single (Z) k) from
        sub_add_cancel _ _)) j
    rw [coordinates_add,Pi.add_apply,hu,shiftWeight,Equiv.apply_symm_apply] at he
    rw [shiftedLevel, dualCoxeter_D] at he
    simp only [profile,r,eps,Pi.single_apply,Fin.ext_iff,rank] at he ⊢
    grind (splits := 20)
  obtain ⟨w,hw⟩ := slide hn _ r h (n-2) (by omega)
  obtain ⟨v,hv⟩ := flip hn _ r hw
  obtain ⟨z,hz⟩ := slide hn _ (-r) hx (n-2) (by omega)
  have he := (T).dynkinCoordinates.injective (hv.trans hz.symm)
  refine ⟨z⁻¹ * (v*w), ?_⟩
  have g : (T).onLattice (z⁻¹ * (v*w)) (T).weylVector = x := by
    rw [onLattice_mul, onLattice_mul, he, ← onLattice_mul, inv_mul_cancel, onLattice_one]
  have u := (sub_eq_iff_eq_add.mp g.symm)
  rw [u, Submodule.coe_add, Submodule.coe_smul_of_tower, Nat.cast_smul_eq_nsmul]
  rfl

end CatLib.WZW.TypeD
