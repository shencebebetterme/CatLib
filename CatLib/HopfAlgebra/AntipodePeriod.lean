/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:22:05 +08:00
-/
module

public import CatLib.HopfAlgebra.Modulus
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.HopfAlgebra.Basic
import CatLib.HopfAlgebra.Modulus.Theorems
import CatLib.HopfAlgebra.AntipodeOrder.Theorems

/-! # Radford's formula from integrals

The two distinguished elements and the actions on the two legs are fixed
before computing the fourth power. The integral proof of R672–673 works
with independent universes for the field and the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Module Coalgebra HopfAlgebra
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]

/-- A distinguished character and a right distinguished grouplike,
with the right-integral convention for the second element. -/
@[ext] structure HopfModulus where
  character : H →ₐ[k] k
  groupLike : Hˣ
  character_spec : Hopf.IsDistinguishedCharacter k character
  groupLike_spec : Hopf.IsRightDistinguishedGroupLike k (groupLike : H)

namespace HopfModulus
variable [FiniteDimensional k H]

theorem existsUnique_character :
    ∃! χ : H →ₐ[k] k, Hopf.IsDistinguishedCharacter k χ := by
  obtain ⟨χ, _, _, hχ, uχ, _⟩ :=
    Hopf.exists_radford_antipode_iterate_four_proved (k := k) (H := H)
  exact ⟨χ, hχ, uχ⟩

theorem existsUnique_groupLike :
    ∃! g : Hˣ, Hopf.IsRightDistinguishedGroupLike k (g : H) := by
  obtain ⟨_, g, _, _, _, hg, ug, _⟩ :=
    Hopf.exists_radford_antipode_iterate_four_proved (k := k) (H := H)
  exact ⟨g, hg, fun a ha => Units.ext (ug a ha)⟩

instance : Unique (HopfModulus k H) where
  default :=
    ⟨(existsUnique_character k H).choose, (existsUnique_groupLike k H).choose,
      (existsUnique_character k H).choose_spec.1, (existsUnique_groupLike k H).choose_spec.1⟩
  uniq m := HopfModulus.ext
    ((existsUnique_character k H).choose_spec.2 _ m.character_spec)
    ((existsUnique_groupLike k H).choose_spec.2 _ m.groupLike_spec)

variable {k H}

/-- Apply the winding automorphisms attached to the character and its
convolution inverse on opposite legs of the coproduct. -/
def winding (χ : H →ₐ[k] k) : H →ₗ[k] H :=
  Hopf.hitRight k (χ.toLinearMap ∘ₗ antipode k) ∘ₗ Hopf.hitLeft k χ.toLinearMap

/-- The winding used in Radford's fourth-power identity. -/
def wind (m : HopfModulus k H) (x : H) : H := winding m.character x

theorem antipode_fourth (m : HopfModulus k H) (x : H) :
    (antipode k)^[4] x = m.groupLike * m.wind x * (↑m.groupLike⁻¹ : H) := by
  obtain ⟨α, g, _, hα, _, hg, _, _, _, _, _, h⟩ :=
    Hopf.exists_radford_antipode_iterate_four_proved (k := k) (H := H)
  have e : m = ⟨α, g, hα, hg⟩ := Subsingleton.elim _ _
  rw [e]
  exact (h x).2.1

end HopfModulus

variable [FiniteDimensional k H]

/-- The linear endomorphism has order dividing four times the dimension. -/
theorem finite_antipode_order_dvd :
    orderOf (antipode k (A := H)) ∣ 4 * finrank k H := by
  obtain ⟨n, _, hdiv, hn⟩ :=
    HopfAlgebra.exists_antipode_iterate_eq_id_proved (k := k) (H := H)
  refine dvd_trans (orderOf_dvd_iff_pow_eq_one.mpr ?_) hdiv
  ext x
  rw [Module.End.pow_apply]
  exact congrFun hn x

theorem finite_antipode_pow_finrank :
    (antipode k (A := H)) ^ (4 * finrank k H) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (finite_antipode_order_dvd k H)

end CatLib
