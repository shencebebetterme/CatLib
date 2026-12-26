/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The presentation of the modular group by generators and relations.
-/
public import Mathlib.GroupTheory.PresentedGroup
public import CatLib.Modular.GroupPresentation

@[expose] public section
/-! # The presentation `SL(2, ℤ) = ⟨s, t | (st)³ = s², s⁴ = 1⟩` -/

open Matrix MatrixGroups ModularGroup

namespace CatLib.ModularGroupPresentation

/-- The relators `(s t)³ s⁻²` and `s⁴` in the free group on `Bool`; the letter `false` stands for
`s` and the letter `true` for `t`. -/
def presentationRelators : Set (FreeGroup Bool) :=
  {(FreeGroup.of false * FreeGroup.of true) ^ 3 * (FreeGroup.of false ^ 2)⁻¹,
    FreeGroup.of false ^ 4}

namespace Presentation

/-- The generator `s` of the presented group. -/
def s : PresentedGroup presentationRelators := PresentedGroup.of false

/-- The generator `t` of the presented group. -/
def t : PresentedGroup presentationRelators := PresentedGroup.of true

/-- The element `u = s t` of the presented group; it has order six. -/
abbrev u : PresentedGroup presentationRelators := s * t

/-- The relation `s⁴ = 1` in the presented group. -/
theorem s_pow_four : s ^ 4 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := presentationRelators)
    (x := FreeGroup.of false ^ 4) (by simp [presentationRelators])
  simpa [s, PresentedGroup.of] using h

/-- The relation `(s t)³ = s²` in the presented group. -/
theorem u_pow_three : u ^ 3 = s ^ 2 := by
  have h := PresentedGroup.one_of_mem (rels := presentationRelators)
    (x := (FreeGroup.of false * FreeGroup.of true) ^ 3 * (FreeGroup.of false ^ 2)⁻¹)
    (by simp [presentationRelators])
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  simpa [u, s, t, PresentedGroup.of] using h

/-- The homomorphism from the presented group to `SL(2, ℤ)` with `s ↦ S` and `t ↦ T`. -/
def toSL : PresentedGroup presentationRelators →* SL(2, ℤ) :=
  PresentedGroup.toGroup (f := fun e => if e then T else S) (by
    intro r hr
    simp only [presentationRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, Bool.false_eq_true, ite_false,
        ite_true]
      decide
    · simp only [map_pow, FreeGroup.lift_apply_of, Bool.false_eq_true, ite_false]
      decide)

/-- The comparison map sends `s` to `S`. -/
theorem toSL_s : toSL s = S := by
  simp [toSL, s]

/-- The comparison map sends `t` to `T`. -/
theorem toSL_t : toSL t = T := by
  simp [toSL, t]

/-- The comparison map sends `u = s t` to `S T`. -/
theorem toSL_u : toSL u = S * T := by
  simp [u, toSL_s, toSL_t]

/-- The abstract generators have the same normal form as every pair satisfying the relations. -/
theorem normal_form (g : PresentedGroup presentationRelators) :
    ∃ (c : PresentedGroup presentationRelators) (a : ℕ) (w : List Bool) (b : ℕ),
      (c = 1 ∨ c = s ^ 2) ∧ a < 3 ∧ b < 2 ∧ g = c * u ^ a * word s t w * s ^ b := by
  apply exists_normal_form s t u_pow_three s_pow_four
  refine PresentedGroup.generated_by _ _ ?_ g
  rintro (_ | _)
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

/-- The inverse homomorphism supplied by the generator relations. -/
noncomputable def fromSL : SL(2, ℤ) →* PresentedGroup presentationRelators :=
  lift s t u_pow_three s_pow_four

theorem fromSL_toSL : fromSL.comp toSL = MonoidHom.id _ := by
  apply PresentedGroup.ext
  rintro (_ | _)
  · change fromSL (toSL s) = s
    rw [toSL_s, fromSL, lift_S]
  · change fromSL (toSL t) = t
    rw [toSL_t, fromSL, lift_T]

theorem toSL_fromSL : toSL.comp fromSL = MonoidHom.id _ := by
  apply hom_ext
  · rw [MonoidHom.comp_apply, fromSL, lift_S, toSL_s, MonoidHom.id_apply]
  · rw [MonoidHom.comp_apply, fromSL, lift_T, toSL_t, MonoidHom.id_apply]

end Presentation

open Presentation

/-- The two-generator presentation of the integral modular group. -/
noncomputable def presentationEquiv : PresentedGroup presentationRelators ≃* SL(2, ℤ) where
  toFun := toSL
  invFun := fromSL
  left_inv g := DFunLike.congr_fun fromSL_toSL g
  right_inv g := DFunLike.congr_fun toSL_fromSL g
  map_mul' := toSL.map_mul

@[simp] theorem presentationEquiv_of_false : presentationEquiv (PresentedGroup.of false) = S :=
  toSL_s

@[simp] theorem presentationEquiv_of_true : presentationEquiv (PresentedGroup.of true) = T :=
  toSL_t

end CatLib.ModularGroupPresentation
