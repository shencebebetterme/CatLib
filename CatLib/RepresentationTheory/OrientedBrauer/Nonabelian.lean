/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:16:12 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.FaithfulIfAbelian
public import CatLib.RepresentationTheory.OrientedBrauer.SuperSkew

/-! # Nonabelianness at the integer parameters

The specializations to super vector spaces are nonfaithful at all
integer parameters, including negative integers and zero. The
matching calculation forces any such specialization to be faithful
if the additive Karoubi envelope has kernels. This proves the
nonabelianness assertion in EGNO 9.12.10(iii) and its analogues
for the categories of EGNO 9.12.13.
-/

@[expose] public section
namespace CatLib.OrientedBrauer
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k]

theorem not_abelian_gl (p q : ℕ) :
    ¬ Nonempty (Abelian (DeligneGL ((p:k) - q))) :=
  not_abelian_of_specialization (σ := none) (.inl rfl) (evaluateSuperGL k p q)
    (superUnit_nonzero k) (evaluateSuperGL_not_faithful k p q)

theorem not_abelian_orthogonal (p q : ℕ) :
    ¬ Nonempty (Abelian (DeligneO ((p:k) - 2 * q))) :=
  not_abelian_of_specialization (σ := some 1) (.inr (.inl rfl)) (evaluateSuperO k p q)
    (superUnit_nonzero k) (evaluateSuperO_not_faithful k p q)

theorem not_abelian_symplectic (p q : ℕ) :
    ¬ Nonempty (Abelian (DeligneSp (2 * (p:k) - q))) :=
  not_abelian_of_specialization (σ := some (-1)) (.inr (.inr rfl)) (evaluateSuperSp k p q)
    (superUnit_nonzero k) (evaluateSuperSp_not_faithful k p q)

/-- No integer circle value gives an abelian general linear interpolation category. -/
theorem not_abelian_gl_int (z : ℤ) :
    ¬ Nonempty (Abelian (DeligneGL (z:k))) := by
  have eq : (z:k) = (z.toNat:k) - ((-z).toNat:k) := by
    exact_mod_cast (show z = (z.toNat:ℤ) - ((-z).toNat:ℤ) by omega)
  rw [eq]
  exact not_abelian_gl k _ _

/-- The same obstruction for a symmetric form. -/
theorem not_abelian_orthogonal_int (z : ℤ) :
    ¬ Nonempty (Abelian (DeligneO (z:k))) := by
  have eq : (z:k) = ((z.toNat + (-z).toNat : ℕ):k) - 2 * ((-z).toNat:k) := by
    exact_mod_cast (show z = ((z.toNat + (-z).toNat : ℕ):ℤ) - 2 * ((-z).toNat:ℤ) by omega)
  rw [eq]
  exact not_abelian_orthogonal k _ _

/-- The same obstruction for a skew form, using the circle parameter. -/
theorem not_abelian_symplectic_int (z : ℤ) :
    ¬ Nonempty (Abelian (DeligneSp (z:k))) := by
  have eq : (z:k) = 2 * (z.toNat:k) - ((z.toNat + (-z).toNat : ℕ):k) := by
    exact_mod_cast (show z = 2 * (z.toNat:ℤ) - ((z.toNat + (-z).toNat : ℕ):ℤ) by omega)
  rw [eq]
  exact not_abelian_symplectic k _ _

end CatLib.OrientedBrauer
