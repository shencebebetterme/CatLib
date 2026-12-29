/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:31:41 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Local

/-! # Support of the two local matrix coefficients

We compress the operators of Palcoux, *Grothendieck rings of rank 5*, §5.2,
pp. 7–8. The inversion coefficient is supported on a lower-unipotent projection.
A nontrivial character on a stabilizer forces the lower coefficient to vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N]
local notation "R" => ZMod N

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (ρ : SL(2,ZMod N) →* (V ≃ₗᵢ[ℂ] V))
local notation "S" => inversion R

/-- Upper-unipotent invariants of a prescribed diagonal type. -/
structure UpperType (χ : DirichletCharacter ℂ N) (k : ℕ) (v : V) : Prop where
  fixed : ρ (upper (k:R)) v = v
  eigen : ∀ u : Rˣ, ρ (diagonal u) v = χ u • v

variable {ρ} {χ ψ : DirichletCharacter ℂ N} {k d : ℕ} {v w : V}

omit [NeZero N] in
theorem UpperType.sub (hv : UpperType ρ χ k v) (hw : UpperType ρ χ k w) :
    UpperType ρ χ k (v - w) where
  fixed := by rw [map_sub, hv.fixed, hw.fixed]
  eigen u := by rw [map_sub, hv.eigen, hw.eigen, smul_sub]

omit [NeZero N] in
theorem UpperType.smul (hv : UpperType ρ χ k v) (c : ℂ) :
    UpperType ρ χ k (c • v) where
  fixed := by rw [map_smul, hv.fixed]
  eigen u := by rw [map_smul, hv.eigen, smul_comm]

theorem UpperType.project (hv : UpperType ρ χ k v) (hd : χ.conductor ∣ d)
    (nil : IsNilpotent (d:R)) : UpperType ρ χ k (lowerProjection ρ d v) where
  fixed := lowerProjection_upper ρ χ k d v hd nil hv.fixed hv.eigen
  eigen := lowerProjection_eigen ρ χ d v hv.eigen

theorem UpperType.upper_multiple (hv : UpperType ρ χ k v) (a : R) :
    ρ (upper ((k:R)*a)) v = v := upper_fixed_all ρ k v hv.fixed a

theorem UpperType.upper_fixed (hv : UpperType ρ χ 1 v) (a : R) :
    ρ (upper a) v = v := by simpa using hv.upper_multiple a

theorem UpperType.inversion_fixed (hv : UpperType ρ χ k v) (dvd : k ∣ d) (a : R) :
    ρ (lower ((d:R)*a)) (ρ S v) = ρ S v := by
  have eq := congrArg (fun g : SL(2,R) => ρ g v) (lower_inversion ((d:R)*a))
  obtain ⟨m, rfl⟩ := dvd
  simpa only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, Nat.cast_mul,
    mul_assoc, ← mul_neg, hv.upper_multiple] using eq

theorem UpperType.inversion_project_right (hw : UpperType ρ ψ k w) (dvd : k ∣ d) (v : V) :
    inner ℂ w (ρ S (lowerProjection ρ d v)) = inner ℂ w (ρ S v) := by
  have h : ρ (upper (d:R)) w = w := by
    obtain ⟨m, rfl⟩ := dvd
    rw [Nat.cast_mul, hw.upper_multiple]
  rw [← unipotentProjection_inversion, inner_unipotentProjection_of_fixed ρ d _ _ h]

theorem UpperType.inversion_project (hv : UpperType ρ χ k v) (hw : UpperType ρ ψ k w)
    (dvd : k ∣ d) (hd : χ.conductor ∣ d) (nil : IsNilpotent (d:R)) :
    inner ℂ (lowerProjection ρ d w) (ρ S (lowerProjection ρ d v)) = inner ℂ w (ρ S v) := by
  rw [lowerProjection_inner_of_fixed ρ d _ _ ((hv.project hd nil).inversion_fixed dvd),
    hw.inversion_project_right dvd]

omit [NeZero N] in
theorem UpperType.inversion_sq (hv : UpperType ρ χ k v) :
    ρ S (ρ S v) = χ (-1) • v := by
  simpa only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hv.eigen,
    Units.val_neg, Units.val_one] using
    congrArg (fun g : SL(2,R) => ρ g v) (CongruenceProjection.inversion_sq (A := R))

omit [NeZero N] in
theorem UpperType.twist_word (hv : UpperType ρ χ k v) (a : R) :
    ρ S (ρ (upper a) (ρ S v)) = χ (-1) • ρ (lower (-a)) v := by
  have eq := congrArg (fun g : SL(2,R) => ρ g (ρ S v)) (lower_inversion (-a))
  simpa only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, neg_neg, hv.inversion_sq,
    map_smul] using eq.symm

theorem UpperType.lower_change (hv : UpperType ρ χ 1 v) (hw : UpperType ρ ψ 1 w)
    (a x : R) (u : Rˣ) (hu : (u:R) = 1 + a*x) :
    inner ℂ w (ρ (lower (a * (u:R))) v) = χ u * inner ℂ w (ρ (lower a) v) := by
  simpa only [Nat.cast_one, one_mul] using
    lower_coefficient ρ χ 1 v w hv.upper_multiple hw.upper_multiple hv.eigen a x u (by simpa using hu)

omit [NeZero N] in
theorem lower_shift (a b : R)
    (fix : ρ (lower b) v = v ∨ ρ (lower b) w = w) :
    inner ℂ w (ρ (lower (a+b)) v) = inner ℂ w (ρ (lower a) v) := by
  rcases fix with h | h
  · rw [lower_add, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, h]
  · rw [add_comm, lower_add, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    have eq := (ρ (lower b)).inner_map_map w (ρ (lower a) v)
    rw [h] at eq
    exact eq

/-- Character cancellation if one of the two test vectors is invariant
under the displacement of the lower parameter. -/
theorem UpperType.lower_zero (hv : UpperType ρ χ 1 v) (hw : UpperType ρ ψ 1 w)
    (a x : R) (u : Rˣ) (hu : (u:R) = 1 + a*x) (move : χ.toUnitHom u ≠ 1)
    (fix : ρ (lower (a*((u:R)-1))) v = v ∨ ρ (lower (a*((u:R)-1))) w = w) :
    inner ℂ w (ρ (lower a) v) = 0 := by
  have h := hv.lower_change hw a x u hu
  rw [show a * (u:R) = a + a*((u:R)-1) by ring, lower_shift a _ fix] at h
  have ne : χ u ≠ 1 := fun eq => move (Units.ext (by rw [MulChar.coe_toUnitHom, eq, Units.val_one]))
  by_contra hn
  exact ne (mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm))

end CatLib.CongruenceProjection
