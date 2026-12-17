/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:03:57 +08:00
-/
module

public import CatLib.ModularFunctor.SurfaceBlocks

/-! # A splitting obstruction for the integer extension of the torus group -/

@[expose] public section
namespace CatLib.ModularFunctor

/-- If a lift `s` of the torus rotation satisfies `s⁴ = γ⁻²` in a central
integer extension, the extension cannot split. A different lift changes the
exponent of its fourth power by a multiple of four. -/
theorem no_splitting_of_torus_fourth_power {G H : Type*} [Group G] [Group H]
    (E : GroupExtension (Multiplicative ℤ) H G) (s : H)
    (central : ∀ n, Commute (E.inl n) s)
    (four : s^4 = E.inl (.ofAdd (-2))) : IsEmpty E.Splitting := by
  constructor
  intro σ
  have mem : σ (E.rightHom s) * s⁻¹ ∈ E.inl.range := by
    have hs : E.rightHom (σ (E.rightHom s)) = E.rightHom s := σ.rightInverse_rightHom _
    rw [E.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]
  obtain ⟨n, hn⟩ := mem
  have lift : E.inl n * s = σ (E.rightHom s) := by simp [hn, mul_assoc]
  have rot : (E.rightHom s)^4 = 1 := by rw [← map_pow, four, E.rightHom_inl]
  have eq : E.inl (n^4 * .ofAdd (-2)) = E.inl 1 := by
    rw [map_mul, map_pow, ← four, ← (central n).mul_pow, lift, ← map_pow, rot, map_one, map_one]
  have impossible := congrArg Multiplicative.toAdd (E.inl_injective eq)
  change 4 • n.toAdd + (-2 : ℤ) = 0 at impossible
  rw [nsmul_eq_mul] at impossible
  omega

/-- In the closed-torus presentation of BK 5.7.7, `s² = γ⁻¹ c` and `c² = 1`
give the required fourth power of the lift. -/
theorem torus_lift_fourth {H : Type*} [Group H] (s γ c : H) (hc : c^2 = 1)
    (comm : Commute γ c) (hs : s^2 = γ⁻¹*c) : s^4 = γ^(-2 : ℤ) := by
  rw [show 4 = 2 * 2 by decide, pow_mul, hs, comm.inv_left.mul_pow, hc, mul_one]
  simp

end CatLib.ModularFunctor
