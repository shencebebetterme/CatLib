/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:18:57 +08:00
-/
module

public import CatLib.GroupTheory.ExtensionObstruction
public import Mathlib.RingTheory.IntegralDomain

/-! # Lifting the obstruction through a cyclic character image -/

@[expose] public section
noncomputable section
namespace CatLib
open ExtensionH2 ScalarCocycle Multiplicative
open scoped Classical
universe u
variable {B k : Type u} [CommGroup B] [Field k]
  {j l : scalarCocycles B (B →* kˣ)} {t : B → B → kˣ}
namespace SelfDualExt
variable [Finite B] [IsAlgClosed k] [CharZero k]
set_option maxHeartbeats 750000

/-- Every sign character of the two-torsion occurs. Extend the character
and use the carry in the exponents of its cyclic image as the factor set. -/
theorem obstruction_surjective : Function.Surjective (obstruction k B) := by
  intro ψ
  obtain ⟨χ,e⟩ := MonoidHom.domRestrict_surjective k (twoTorsion B) ψ
  let : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := χ.range)
  let n : ℤ := orderOf g
  have pos : 0 < n := Int.natCast_pos.mpr (orderOf_pos g)
  choose r hr using fun x => Subgroup.mem_zpowers_iff.mp (hg (χ.rangeRestrict x))
  let d (x : B) := r x % n
  have pow (x : B) : g ^ d x = χ.rangeRestrict x := (zpow_mod_orderOf g (r x)).trans (hr x)
  have bound (x : B) : 0 ≤ d x ∧ d x < n :=
    ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩
  have dvd (x y : B) : n ∣ d x + d y - d (x*y) := by
    apply orderOf_dvd_iff_zpow_eq_one.mpr
    simp [zpow_sub,zpow_add,pow]
  choose a ha using dvd
  have d1 : d 1 = 0 := by
    have dv : n ∣ d 1 := orderOf_dvd_iff_zpow_eq_one.mpr (by rw [pow,map_one])
    have h := bound 1
    by_contra ne
    exact h.2.not_ge (Int.le_of_dvd (by omega) dv)
  have a1 : a 1 1 = 0 := by
    apply mul_left_cancel₀ pos.ne'
    rw [← ha,one_mul,d1]
    simp
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨p,hp⟩ := RootableBy.surjective_pow kˣ ℕ (orderOf_pos g).ne' g.val
  have base (x : B) : χ x = p ^ (n * d x) := by
    rw [zpow_mul,show p ^ n = g.val by simpa only [n,zpow_natCast] using hp]
    exact (congrArg Subtype.val (pow x)).symm
  let t (x y : B) := p ^ (d x * d y)
  let u (x y : B) := χ ^ a x y
  have mul (x y z : B) : t x z * t y z = u x y z * t (x*y) z := by
    simp only [u,t,MonoidHom.zpow_apply,base,← zpow_mul,← zpow_add]
    congr 1
    rw [mul_right_comm n,← ha]
    ring
  have coc : u ∈ scalarCocycles B (B →* kˣ) := by
    intro x y z
    change u (x*y) z * u x y = u y z * u x (y*z)
    simp only [u,← zpow_add]
    congr 1
    apply mul_left_cancel₀ pos.ne'
    rw [mul_add,mul_add,← ha,← ha,← ha,← ha,mul_assoc]
    abel
  let j : scalarCocycles B (B →* kˣ) := ⟨u,coc⟩
  have paired : SectionPairing j t := ⟨fun x y => by simp only [t,mul_comm (d x)],mul⟩
  let X : selfDualExt k B := ⟨classes _ _ j,j,t,paired,rfl⟩
  refine ⟨X,MonoidHom.ext fun x => ?_⟩
  rw [obstruction_apply (a := X) (j := j) rfl x,← e]
  change (χ ^ a x x) x.val / (χ ^ a 1 1) x.val = χ x
  rw [a1,zpow_zero,MonoidHom.one_apply,div_one,MonoidHom.zpow_apply]
  by_cases one : χ x = 1
  · rw [one,one_zpow]
  have nz : d x ≠ 0 := fun z => one (by rw [base x,z,mul_zero,zpow_zero])
  have h := bound x
  have b := ha x x
  rw [show x.val * x.val = 1 from (pow_two _).symm.trans x.property,d1,sub_zero] at b
  have m : a x x = 1 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have := mul_nonpos_of_nonneg_of_nonpos pos.le (show a x x ≤ 0 by omega)
      omega
    · have := mul_le_mul_of_nonneg_left (show 2 ≤ a x x by omega) pos.le
      omega
  rw [m,zpow_one]

end SelfDualExt
end CatLib
