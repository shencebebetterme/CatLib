/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:23:39 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryForm
public import CatLib.GroupTheory.UnitaryHyperbolicBlock
public import CatLib.GroupTheory.UnitaryBasisMatrix
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center

/-! # Hyperbolic subgroups of special unitary groups over finite fields

For the involution of the quadratic extension, every nondegenerate
Hermitian form admits an orthonormal basis. Applying this to the
hyperbolic form realizes the standard representation and its conjugate
dual as a subgroup of the standard special unitary group.
-/

public section
namespace CatLib.Unitary

open Matrix Subgroup
open scoped Matrix MatrixGroups

variable {F : Type*} [Field F] [Finite F] [StarRing F] {Q r n : ℕ}

/-- SLᵣ(F) embeds in SUₙ(F) whenever 2r ≤ n. -/
theorem exists_hyperbolic_embedding (hq : 2 ≤ Q) (card : Nat.card F = Q ^ 2)
    (star_pow : ∀ x : F, star x = x ^ Q) (rn : 2*r ≤ n) :
    ∃ f : SL(r,F) →* specialUnitaryGroup (Fin n) F, Function.Injective f := by
  obtain ⟨P,hp,gram⟩ := exists_gram hq card star_pow (hyperbolicForm r F)
    (hyperbolicForm_hermitian r F) (hyperbolicForm_unit r F)
  refine exists_special_of_le ?_ (hyperbolic r F) (hyperbolic_injective r F) hyperbolic_det P hp ?_
  · simpa [Nat.card_eq_fintype_card, two_mul] using rn
  · intro g
    rw [gram]
    exact hyperbolic_preserves g

/-- Modulo any central subgroup, the kernel of the hyperbolic action
is central in the special linear group. -/
theorem exists_hyperbolic (hq : 2 ≤ Q) (card : Nat.card F = Q ^ 2)
    (star_pow : ∀ x : F, star x = x ^ Q) (rn : 2*r ≤ n)
    (N : Subgroup (specialUnitaryGroup (Fin n) F)) [N.Normal]
    (cent : N ≤ center (specialUnitaryGroup (Fin n) F)) :
    ∃ f : SL(r,F) →* (specialUnitaryGroup (Fin n) F ⧸ N), f.ker ≤ center SL(r,F) := by
  obtain ⟨f,inj⟩ := exists_hyperbolic_embedding hq card star_pow rn
  refine ⟨(QuotientGroup.mk' N).comp f, ?_⟩
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  exact (comap_mono cent).trans (comap_center_le_center inj)

end CatLib.Unitary
