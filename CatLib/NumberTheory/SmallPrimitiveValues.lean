/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:03:44 +08:00
-/
module

public import CatLib.NumberTheory.SmallRealConductors

/-! # Small even characters of order dividing four

At conductor five the nontrivial even character is unique. Conductor
ten cannot occur. At the small odd conductors relevant to the joint
bound, the class of two generates the units modulo sign.
-/

@[expose] public section
namespace CatLib
open DirichletCharacter
variable {k : Type*} [Field k] {N : ℕ}

/-- Reduction modulo five is injective on the units modulo ten. -/
theorem conductor_ne_ten (χ : DirichletCharacter k N) : χ.conductor ≠ 10 := by
  suffices ∀ m : ℕ, m = 10 → ∀ ψ : DirichletCharacter k m, ¬ ψ.IsPrimitive from
    fun h => this _ h _ χ.primitiveCharacter_isPrimitive
  rintro _ rfl ψ prim
  have ker : ∀ x : (ZMod 10)ˣ, ZMod.unitsMap (by decide : 5 ∣ 10) x = 1 → x = 1 := by
    decide +kernel
  have factor : ψ.FactorsThrough 5 := by
    apply (factorsThrough_iff_ker_unitsMap (by decide : 5 ∣ 10)).mpr
    intro x hx
    rw [MonoidHom.mem_ker, ker x hx, map_one]
  have h := ψ.conductor_dvd_of_mem_conductorSet (d := 5) factor
  rw [(isPrimitive_def _).mp prim] at h
  omega

private theorem at_five {m n : ℕ} (hm : m = 5) (hn : n = 5)
    (χ : DirichletCharacter k m) (ψ : DirichletCharacter k n)
    (same : χ 2 = ψ 2) (dm : m ∣ N) (dn : n ∣ N) :
    changeLevel dm χ = changeLevel dn ψ := by
  subst m n
  apply congrArg (changeLevel dm)
  apply MulChar.equivToUnitHom.injective
  let z : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hz : (z : ZMod 5) = 2 := by decide +kernel
  have zval : χ.toUnitHom z = ψ.toUnitHom z := by
    apply Units.ext
    rw [MulChar.coe_toUnitHom, MulChar.coe_toUnitHom, hz, same]
  have gen : ∀ u : (ZMod 5)ˣ, ∃ j : Fin 4, u = z^j.val := by decide +kernel
  apply MonoidHom.ext
  intro u
  obtain ⟨j, rfl⟩ := gen u
  change χ.toUnitHom _ = ψ.toUnitHom _
  rw [map_pow, map_pow, zval]

/-- There is just one nontrivial even character of conductor five at a
fixed ambient level. -/
theorem even_five_unique (χ ψ : DirichletCharacter k N)
    (even : χ.Even) (even' : ψ.Even)
    (moves : ∃ u, χ.toUnitHom u ≠ 1) (moves' : ∃ u, ψ.toUnitHom u ≠ 1)
    (five : χ.conductor = 5) (five' : ψ.conductor = 5) : χ = ψ := by
  rw [← χ.changeLevel_primitiveCharacter, ← ψ.changeLevel_primitiveCharacter]
  apply at_five five five'
  rw [primitive_two_of_conductor_five χ even moves five,
    primitive_two_of_conductor_five ψ even' moves' five']

set_option maxHeartbeats 1200000 in
private theorem small_two_generates (m : ℕ)
    (small : m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 ∨ m = 25) :
    ∀ v : (ZMod m)ˣ, (v : ZMod m) = 2 → ∀ u : (ZMod m)ˣ,
      ∃ i : Fin 10, u = v^i.val ∨ u = -v^i.val := by
  rcases small with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- At the small odd levels needed for the quartic bound, the primitive
value at two is a nontrivial value of the ambient character. -/
theorem even_small_at_two [NeZero N] (χ : DirichletCharacter k N) (even : χ.Even)
    (moves : ∃ u, χ.toUnitHom u ≠ 1)
    (small : χ.conductor = 9 ∨ χ.conductor = 11 ∨ χ.conductor = 13 ∨
      χ.conductor = 15 ∨ χ.conductor = 25) :
    ∃ u, χ.primitiveCharacter 2 = (χ.toUnitHom u : k) ∧ χ.toUnitHom u ≠ 1 := by
  obtain ⟨factor, sign⟩ := even_primitive_values χ even
  have odd : _root_.Odd χ.conductor := Nat.odd_iff.mpr (by omega)
  let v := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr odd)
  have val : (v : ZMod χ.conductor) = 2 := by simp [v]
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective χ.conductor_dvd_level v
  refine ⟨u, ?_, ?_⟩
  · rw [factor, hu, MulChar.coe_toUnitHom, val]
  · intro fixed
    rw [factor, hu] at fixed
    obtain ⟨x, hx⟩ := moves
    apply hx
    rw [factor]
    obtain ⟨i, e | e⟩ := small_two_generates _ small v val
      (ZMod.unitsMap χ.conductor_dvd_level x)
    · rw [e, map_pow, fixed, one_pow]
    · rw [e, ← neg_one_mul, map_mul, sign, map_pow, fixed, one_pow, one_mul]

end CatLib
