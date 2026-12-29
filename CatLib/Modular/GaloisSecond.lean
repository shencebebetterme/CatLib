/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:55:34 +08:00
-/
module

public import CatLib.Modular.CongruenceGaloisCoordinates
public import CatLib.NumberTheory.CongruenceProjection.Diagonal

/-! # Galois transport of the second rotation

The second word can be transported across a twist-one row by a congruence
identity, giving the vacuum propagation in Palcoux, *Grothendieck rings of
rank 5*, (5.2), p. 7. At an arbitrary row a power of its twist remains,
which still transports zero entries.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace Classical

/-- The change of variable for the squared twist. Both upper corrections
are integral since the unit is written as one plus twice a parameter. -/
theorem second_galois_word {A : Type*} [CommRing A] (u : Aˣ) (t : A)
    (ht : (u:A) = 1 + 2*t) :
    (inversion A * diagonal u⁻¹) * upper (2*(u:A)) * (inversion A * diagonal u⁻¹) =
      upper (-t) * (inversion A * upper 2 * inversion A) * diagonal u⁻¹ * upper (t*(u:A)) := by
  apply Subtype.ext
  change (!![0,-1;1,0] * !![_,0;0,_]) * !![1,_;0,1] * (!![0,-1;1,0] * !![_,0;0,_]) =
    !![1,_;0,1] * (!![0,-1;1,0] * !![1,2;0,1] * !![0,-1;1,0]) * !![_,0;0,_] * !![1,_;0,1]
  have inv : (u:A)*(↑u⁻¹:A) = 1 := u.mul_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind

variable {N : ℕ} [NeZero N] {L : Type*} [Fintype L]
local notation "R" => ZMod N
local notation "V" => EuclideanSpace ℂ L
variable {θ : L → ℂ} {S : L → L → ℂ} (M : CongruenceMatrices (N:=N) θ S)
local notation "ρ" => M.action
local notation "s" => inversion R

namespace CongruenceMatrices

/-- The second rotation, in the convention of the upper generator of the
chosen congruence action. -/
def second : V ≃ₗᵢ[ℂ] V := ρ (s * upper 2 * s)

omit [NeZero N] in
theorem second_apply (v : V) : M.second v = ρ s (ρ (upper 2) (ρ s v)) := by
  simp only [second, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

omit [NeZero N] in
theorem second_coord (i j : L) : M.second (basisVector i) j =
    ∑ b, S i b * θ b ^ 2 * S b j := by
  have e : coordinateMatrix M.second = coordinateMatrix (ρ s) *
      (coordinateMatrix (ρ (upper 2)) * coordinateMatrix (ρ s)) := by
    simp only [second, map_mul, mul_assoc]
  rw [← coordinateMatrix_apply, e, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [← map_mul, coordinateMatrix_apply, coordinateMatrix_apply, M.inversion_coord]
  change S b j * (ρ (upper 2) (ρ s (basisVector i)) b) = _
  rw [← show (↑(2:ℕ):R) = 2 from Nat.cast_ofNat, upper_coord_pow M, M.inversion_coord]
  ring

omit [NeZero N] in
theorem second_swap (symm : ∀ i j, S i j = S j i) (i j : L) :
    M.second (basisVector i) j = M.second (basisVector j) i := by
  rw [second_coord, second_coord]
  exact Finset.sum_congr rfl fun b _ => by rw [symm i b, symm j b]; ring

variable (u : (ZMod N)ˣ) (σ : ℂ ≃+* ℂ) {ζ : ℂ} (primitive : IsPrimitiveRoot ζ N)
  (power : σ ζ = ζ^(u:ZMod N).val)
  (diag : ∀ b w, M.action (inversion (ZMod N)) (M.action (diagonal u⁻¹) (basisVector b)) w = σ (S b w))

include primitive power diag in
/-- Matrix Galois action on the second rotation before restricting to
fixed-twist columns. -/
theorem galois_second_matrix (t : R) (ht : (u:R) = 1 + 2*t) :
    σ.toRingHom.mapMatrix (coordinateMatrix M.second) =
      coordinateMatrix (ρ (upper (-t) * (s * upper 2 * s) * diagonal u⁻¹ * upper (t*(u:R)))) := by
  let f := coordinateMatrix.comp M.action
  let γ := σ.toRingHom.mapMatrix (m:=L)
  have hs : γ (f s) = f (s * diagonal u⁻¹) := by
    ext i j
    change σ (coordinateMatrix (ρ s) i j) = coordinateMatrix (ρ (s * diagonal u⁻¹)) i j
    rw [coordinateMatrix_apply, coordinateMatrix_apply, M.inversion_coord,
      map_mul M.action, LinearIsometryEquiv.coe_mul, Function.comp_apply, diag]
  have h1 : γ (f (upper 1)) = f (upper (u:R)) := M.galois_upper_matrix u σ primitive power
  have h2 : γ (f (upper 2)) = f (upper (2*(u:R))) := by
    have h : upper (2:R) = upper 1 * upper 1 := by rw [upper_mul, one_add_one_eq_two]
    rw [h, map_mul f, map_mul γ, h1,
      ← map_mul f, upper_mul, two_mul]
  change γ (f (s * upper 2 * s)) = f _
  rw [map_mul f, map_mul f, map_mul γ, map_mul γ, hs, h2, ← map_mul f, ← map_mul f,
    second_galois_word u t ht]

include primitive power diag in
/-- At a twist-one input the left correction is a power of the output twist. -/
theorem galois_second (i j : L) (hi : θ i = 1) :
    ∃ n : ℕ, σ (M.second (basisVector i) j) =
      θ j ^ n * M.second (ρ (diagonal u⁻¹) (basisVector i)) j := by
  obtain ⟨t, ht⟩ := unit_one_add_two u
  refine ⟨(-t).val, ?_⟩
  have h := congrArg (fun A : Matrix L L ℂ => A j i)
    (M.galois_second_matrix u σ primitive power diag t ht)
  change σ (coordinateMatrix M.second j i) =
    coordinateMatrix (ρ (upper (-t) * (s * upper 2 * s) * diagonal u⁻¹ * upper (t*(u:R)))) j i at h
  have fix : ρ (upper (t*(u:R))) (basisVector i) = basisVector i := by
    have eq := M.upper_fixed_basis (t*(u:R)).val i (by rw [hi, one_pow])
    simpa only [ZMod.natCast_zmod_val] using eq
  rw [coordinateMatrix_apply, coordinateMatrix_apply, map_mul, map_mul, map_mul,
    LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul,
    Function.comp_apply, Function.comp_apply, Function.comp_apply, fix, upper_param] at h
  exact h

include primitive power diag in
theorem galois_second_fixed (i j : L) (hi : θ i = 1) (hj : θ j = 1) :
    M.second (ρ (diagonal u⁻¹) (basisVector i)) j = σ (M.second (basisVector i) j) := by
  obtain ⟨n, h⟩ := M.galois_second u σ primitive power diag i j hi
  simpa only [hj, one_pow, one_mul] using h.symm

include primitive power diag in
theorem galois_second_zero (i j : L) (hi : θ i = 1) (zero : M.second (basisVector i) j = 0) :
    M.second (ρ (diagonal u⁻¹) (basisVector i)) j = 0 := by
  obtain ⟨n, h⟩ := M.galois_second u σ primitive power diag i j hi
  have nz : θ j ≠ 0 := by
    intro hj
    have eq := M.upper_pow_level j
    rw [hj, zero_pow (NeZero.ne N)] at eq
    exact zero_ne_one eq
  rw [zero, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ nz)

end CongruenceMatrices

end CatLib.CongruenceProjection
