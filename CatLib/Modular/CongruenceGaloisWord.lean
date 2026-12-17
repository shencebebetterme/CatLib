/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:16:32 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection

/-! # Diagonal Galois symmetry from squared-twist symmetry

This is the matrix argument of Dong–Lin–Ng, (5.9). With a column-vector
action the positive power on the cyclotomic field occurs on `S H(u⁻¹)`.
-/

@[expose] public section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups

/-- The Bruhat word (5.9) for the diagonal of an invertible residue. -/
theorem diagonal_word {R : Type*} [CommRing R] (u : Rˣ) :
    upper (u:R) * inversion R * upper (↑u⁻¹:R) * inversion R * upper (u:R) =
      diagonal u * inversion R := by
  apply Subtype.ext
  change !![1,_;0,1]*!![0,-1;1,0]*!![1,_;0,1]*!![0,-1;1,0]*!![1,_;0,1] =
    !![_,0;0,_]*!![0,-1;1,0]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

/-- The positive-power diagonal word can equally be written using the inverse
diagonal on the right of the modular inversion. -/
theorem diagonal_mul_inversion {R : Type*} [CommRing R] (u : Rˣ) :
    diagonal u * inversion R = inversion R * diagonal u⁻¹ := by
  apply Subtype.ext
  change !![_,0;0,_]*!![0,-1;1,0]=!![0,-1;1,0]*!![_,0;0,_]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

/-- The formula for the Galois diagonal needs only the congruence
representation and the squared-twist symmetry once `S²` is rational.
Here `σ` acts entrywise on matrices and takes the twist to its `u`th power.
The variable `H` may be any group carrying this action. -/
theorem galois_inversion_eq_diagonal_word {N : ℕ} [NeZero N] {H : Type*} [Group H]
    (ρ : SL(2,ZMod N) →* H) (σ : H →* H) (u : (ZMod N)ˣ)
    (power : σ (ρ (upper 1))=ρ (upper (u:ZMod N)))
    (rational : σ (ρ (inversion (ZMod N))^2)=ρ (inversion (ZMod N))^2)
    (twist : let G := σ (ρ (inversion (ZMod N))) * (ρ (inversion (ZMod N)))⁻¹
      G * ρ (upper 1) * G⁻¹=ρ (upper ((u:ZMod N)^2))) :
    σ (ρ (inversion (ZMod N))) = ρ (inversion (ZMod N)) * ρ (diagonal u⁻¹) := by
  let s := ρ (inversion (ZMod N))
  let t (a : ZMod N) := ρ (upper a)
  let g := σ s * s⁻¹
  have left : g*s=σ s := by simp [g,mul_assoc]
  have right : σ s=s*g⁻¹ := by
    rw [map_pow] at rational
    change (σ s)^2=s^2 at rational
    rw [pow_two,pow_two] at rational
    calc
      σ s = σ s * σ s * (σ s)⁻¹ := by simp [mul_assoc]
      _ = s*g⁻¹ := by rw [rational]; simp [g,mul_assoc]
  have powt (a : ZMod N) (n : ℕ) : t a^n=t (a*n) := by
    simp only [t,←map_pow,upper_pow]
  have adj : g * t (↑u⁻¹:ZMod N) * g⁻¹ = t (u:ZMod N) := by
    have h := congrArg (· ^ ((u⁻¹: (ZMod N)ˣ):ZMod N).val) twist
    change (g*t 1*g⁻¹) ^ _ = (t ((u:ZMod N)^2))^_ at h
    have cp (a : H) (n : ℕ) : (g*a*g⁻¹)^n=g*a^n*g⁻¹ := (map_pow (MulAut.conj g) a n).symm
    rw [cp,powt,powt,one_mul,ZMod.natCast_zmod_val] at h
    simpa only [pow_two,mul_assoc,Units.mul_inv, mul_one] using h
  have word : ∀ v : (ZMod N)ˣ,t (v:ZMod N)*s*t (↑v⁻¹:ZMod N)*s*t (v:ZMod N)=ρ (diagonal v)*s :=
    fun v => by simpa only [t,s,map_mul] using congrArg ρ (diagonal_word v)
  have one : diagonal (1:(ZMod N)ˣ)=1 := by
    apply Subtype.ext
    change !![_,0;0,_]=(1 : Matrix (Fin 2) _ (ZMod N))
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have relation : t 1*s*t 1*s*t 1=s := by simpa only [Units.val_one,inv_one,one,map_one,one_mul] using word 1
  have applied := congrArg σ relation
  change σ (t 1)=t (u:ZMod N) at power
  simp only [map_mul,power] at applied
  have cancel : g⁻¹*t (u:ZMod N)*g=t (↑u⁻¹:ZMod N) := by rw [←adj]; group
  calc
    σ s = t (u:ZMod N)*σ s*t (u:ZMod N)*σ s*t (u:ZMod N) := applied.symm
    _ = t (u:ZMod N)*s*(g⁻¹*t (u:ZMod N)*g)*s*t (u:ZMod N) := by
      nth_rw 1 [right]; nth_rw 1 [←left]; group
    _ = ρ (diagonal u)*s := by rw [cancel,word]
    _ = s*ρ (diagonal u⁻¹) := by simpa only [s,map_mul] using congrArg ρ (diagonal_mul_inversion u)

end CatLib.CongruenceProjection
