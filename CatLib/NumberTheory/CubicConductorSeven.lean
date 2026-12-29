/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:48:32 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticCharacterConductor
public import CatLib.NumberTheory.QuadraticCyclotomicCharacter
public import CatLib.NumberTheory.SmallRealConductors
public import CatLib.NumberTheory.ComplexStabilizer
public import CatLib.NumberTheory.CyclicCubicEmbeddings

/-! # The real cubic field of conductor seven

The kernel of the primitive even character at seven consists of the
two signs. Thus a field realizing the character contains the real
cyclotomic period of length two. Its three conjugates have spread seven.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicCubic
open scoped Classical
open ZMod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem kernel_sign {c : ℕ} (seven : c = 7) (ψ : (ZMod c)ˣ →* ℂˣ)
    (neg : ψ (-1) = 1) (nontrivial : ∃ u, ψ u ≠ 1) (u : (ZMod c)ˣ) (hu : ψ u = 1) :
    u = 1 ∨ u = -1 := by
  subst c
  have gen : ∀ a : (ZMod 7)ˣ, a ≠ 1 → a ≠ -1 → ∀ b : (ZMod 7)ˣ,
      ∃ i : Fin 3, b = a^i.val ∨ b = -a^i.val := by decide +kernel
  by_contra! h
  obtain ⟨b,hb⟩ := nontrivial
  apply hb
  obtain ⟨i,hi|hi⟩ := gen u h.1 h.2 b
  · rw [hi,map_pow,hu,one_pow]
  · rw [hi,← neg_one_mul,map_mul,neg,map_pow,hu,one_pow,one_mul]

private theorem poly {z : ℂ} (hz : IsPrimitiveRoot z 7) :
    (z+z⁻¹)^3 + (z+z⁻¹)^2 - 2*(z+z⁻¹) - 1 = 0 := by
  have hn := hz.ne_zero (by decide)
  have w : z^3*(z-1)*((z+z⁻¹)^3 + (z+z⁻¹)^2 - 2*(z+z⁻¹) - 1) = z^7 - 1 := by
    field_simp
    ring
  rw [hz.pow_eq_one,sub_self] at w
  exact (mul_eq_zero.mp w).resolve_left
    (mul_ne_zero (pow_ne_zero 3 hn) (sub_ne_zero.mpr (hz.ne_one (by decide))))

private theorem length {O : Order} {x : Triple} (mem : x ∈ O.toSubring)
    (p : ∀ i, (x i)^3 + (x i)^2 - 2*x i - 1 = 0) : spread x = 7 := by
  have n : 0 < spread x := by
    refine (spread_nonneg _).lt_of_ne fun h => ?_
    obtain ⟨a,ha⟩ := O.fixed mem (spread_zero _ h.symm).1
    have he : a^3 + a^2 - 2*a - 1 = 0 := by
      have v := p 0
      rw [ha,Pi.intCast_apply] at v
      exact_mod_cast v
    have dvd : a ∣ (1:ℤ) := ⟨a^2+a-2,by linarith⟩
    rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr dvd) with rfl|rfl <;> norm_num at he
  have alt := (O.nonsingular mem n).2
  unfold alternant at alt
  obtain ⟨u,c⟩ := mul_ne_zero_iff.mp alt
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp u
  have pair (i j : Fin 3) (ne : x i - x j ≠ 0) :
      x i ^2 + x i * x j + x j ^2 + x i + x j - 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left ne
    linear_combination p i - p j
  have f := pair 0 1 a
  have g := pair 1 2 b
  have j := pair 2 0 c
  have t : tr x = -1 := by
    apply (sub_eq_zero.mp ?_)
    apply (mul_eq_zero.mp ?_).resolve_left c
    unfold tr
    linear_combination g - f
  have v : middle x = -2 := by
    have w := congrArg (fun y : ℝ => 2*y^2 + 2*y) t
    unfold tr at w
    unfold middle
    linear_combination (w - f - g - j) / 3
  rw [spread,t,v]
  norm_num

variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] [IsGalois ℚ K]

/-- A nontrivial even character pulled back from the cubic field forces
a length-seven projection when its conductor is seven. -/
theorem Frame.conductor_seven (F : Frame K) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (even : χ.Even) (moves : ∃ u, χ.toUnitHom u ≠ 1)
    (fixed : ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ),
      τ (stdAddChar (1 : ZMod N)) = stdAddChar (1 : ZMod N) ^ (u : ZMod N).val →
      (∀ x ∈ K, τ x = x) → χ.toUnitHom u = 1)
    (seven : χ.conductor = 7) :
    ∃ x ∈ F.order.toSubring, spread x = 7 := by
  let := NeZero.mk χ.conductor_ne_zero
  let z := stdAddChar (1 : ZMod χ.conductor)
  have root : IsPrimitiveRoot z 7 :=
    Eq.mp (congrArg (IsPrimitiveRoot z) seven) (stdAddChar_one_primitive χ.conductor)
  have int := (root.isIntegral (by decide)).add (root.inv.isIntegral (by decide))
  have mem : z+z⁻¹ ∈ K := by
    apply mem_of_stabilizer K int.tower_top
    intro τ fix
    let r := stdAddChar_one_primitive N
    let u := r.autToPow ℚ τ
    have h := (r.autToPow_spec ℚ τ).symm
    have eq := fixed u τ h fix
    obtain ⟨factor,neg⟩ := even_primitive_values χ even
    have moving : ∃ v, χ.primitiveCharacter.toUnitHom v ≠ 1 := by
      obtain ⟨a,ha⟩ := moves
      rw [factor] at ha
      exact ⟨_,ha⟩
    rw [factor] at eq
    have act : τ z = stdAddChar (ZMod.unitsMap χ.conductor_dvd_level u : ZMod χ.conductor) :=
      QuadraticCharacter.restrict_root_action χ.conductor_dvd_level (h.trans (stdAddChar_pow_val _))
    rw [map_add,map_inv₀,act]
    rcases kernel_sign seven _ neg moving _ eq with a|a
    · rw [a,Units.val_one]
    · rw [a,Units.val_neg,Units.val_one,AddChar.map_neg_eq_inv,inv_inv,add_comm]
  refine ⟨_,F.mem_order mem int,length (F.mem_order mem int) fun i => ?_⟩
  apply Complex.ofReal_injective
  have eq := congrArg (F.σ ^ i.val) (poly root)
  simpa only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_zero,F.ofReal mem,map_sub,map_add,
    map_pow,map_mul,map_ofNat,map_one,map_zero] using eq

end CatLib.CyclicCubic
