/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:20:36 +08:00
-/
module

public import CatLib.Modular.CongruenceGaloisWord
public import CatLib.Modular.CongruenceCoordinates

/-! # Galois action on the simple coordinates of a congruence representation

For a symmetric modular matrix, the signed Galois permutation and the
squared-twist relation imply the inverse-diagonal action on every entry.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups BigOperators Classical
variable {N : ℕ} [NeZero N] {L : Type*} [Fintype L]
local notation "V" => EuclideanSpace ℂ L
local notation "R" => ZMod N
local notation "A" => Matrix L L ℂ

variable {θ : L → ℂ} {S : L → L → ℂ} (M : CongruenceMatrices (N := N) θ S)

/-- The Galois power on the upper generator in the distinguished basis. -/
theorem CongruenceMatrices.galois_upper_matrix
    (u : Rˣ) (σ : ℂ ≃+* ℂ) {ζ : ℂ} (primitive : IsPrimitiveRoot ζ N)
    (power : σ ζ = ζ^(u:R).val) :
    σ.toRingHom.mapMatrix (coordinateMatrix (M.action (upper 1))) =
      coordinateMatrix (M.action (upper (u:R))) := by
  have field (i : L) : σ (θ i) = θ i^(u:R).val := by
    obtain ⟨k,_,hk⟩ := primitive.eq_pow_of_pow_eq_one (M.upper_pow_level i)
    rw [←hk,map_pow,power,←pow_mul,←pow_mul,mul_comm]
  ext i j
  change σ (coordinateMatrix (M.action (upper 1)) i j) = _
  rw [coordinateMatrix_apply, coordinateMatrix_apply, M.upper_coord, M.upper_param]
  by_cases h : i = j <;> simp [h, basisVector, field]

/-- The diagonal Galois symmetry on normalized entries follows from the
signed permutation of the rows and the squared-twist symmetry of its labels.
Only the power of the automorphism on a primitive level root is needed. -/
theorem CongruenceMatrices.diagonal_action_of_signed_galois
    (u : Rˣ) (σ : ℂ ≃+* ℂ) {ζ : ℂ} (primitive : IsPrimitiveRoot ζ N)
    (power : σ ζ = ζ^(u:R).val) (symm : ∀ i j, S i j=S j i)
    (π : Equiv.Perm L) (ε : L → ℂ) (sign : ∀ i, ε i^2=1)
    (row : ∀ i j, σ (S j i)=ε i * S j (π i))
    (twist : ∀ i, θ (π i)=θ i^((u:R).val^2)) (b w : L) :
    M.action (inversion R) (M.action (diagonal u⁻¹) (basisVector b)) w = σ (S b w) := by
  let ρ := (coordinateMatrix.comp M.action).toHomUnits
  let φ := Units.map (σ.toRingHom.mapMatrix (m := L)).toMonoidHom
  let s := ρ (inversion R)
  let t (a : R) := ρ (upper a)
  have cs (i j : L) : (s.val) i j = S j i :=
    (coordinateMatrix_apply _ _ _).trans (M.inversion_coord j i)
  have ct (n : ℕ) (i j : L) : (t n).val i j = if i=j then θ i^n else 0 := by
    change coordinateMatrix (M.action (upper (n:R))) i j = _
    rw [coordinateMatrix_apply,upper_coord_pow]
    by_cases h : i=j <;> simp [h,basisVector]
  have entry (x : Aˣ) (i j : L) : (φ x).val i j=σ (x.val i j) := rfl
  have hp : φ (t 1) = t (u:R) := Units.ext (M.galois_upper_matrix u σ primitive power)
  have rat : φ (s^2)=s^2 := by
    apply Units.ext
    ext i j
    rw [entry,Units.val_pow_eq_pow_val,pow_two,Matrix.mul_apply,map_sum]
    change _ = ∑ k, s.val i k * s.val k j
    simp only [map_mul,cs]
    calc
      _ = ∑ k, S (π k) i * S j (π k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [symm k i,row k i,row k j,symm i (π k)]
        linear_combination (S (π k) i * S j (π k)) * sign k
      _ = _ := Equiv.sum_comp π (fun k => S k i * S j k)
  let g : A := fun i j => if π i=j then ε i else 0
  have gs : g*s.val=(φ s).val := by
    ext i j
    rw [Matrix.mul_apply,entry,cs,row]
    simp [g,ite_mul,cs]
  have move : (φ s * s⁻¹).val = g := by
    rw [Units.val_mul,←gs,mul_assoc,Units.mul_inv,mul_one]
  have adj : (φ s*s⁻¹) * t 1 * (φ s*s⁻¹)⁻¹ = t ((u:R)^2) := by
    apply (mul_inv_eq_iff_eq_mul).2
    apply Units.ext
    ext i j
    change (((φ s * s⁻¹).val * (t 1).val) : A) i j = (((t ((u:R)^2)).val * (φ s * s⁻¹).val) : A) i j
    rw [move,Matrix.mul_apply,Matrix.mul_apply]
    have t1 (a c : L) : (t 1).val a c = if a=c then θ a else 0 := by simpa only [Nat.cast_one,pow_one] using ct 1 a c
    have t2 (a c : L) : (t ((u:R)^2)).val a c = if a=c then θ a^((u:R).val^2) else 0 := by
      have h := ct ((u:R).val^2) a c
      rw [Nat.cast_pow,ZMod.natCast_zmod_val] at h
      exact h
    simp only [t1,t2,g,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    by_cases h : π i=j
    · subst j; simp [twist,mul_comm]
    · simp [h]
  have eq := galois_inversion_eq_diagonal_word ρ φ u hp rat adj
  have term := congrArg (fun a : Aˣ => a.val w b) eq
  rw [← map_mul] at term
  change _ = coordinateMatrix (M.action (inversion R * diagonal u⁻¹)) w b at term
  rw [coordinateMatrix_apply,map_mul,LinearIsometryEquiv.coe_mul,Function.comp_apply] at term
  exact term.symm.trans ((entry s w b).trans (congrArg σ (cs w b)))

end CatLib.CongruenceProjection
