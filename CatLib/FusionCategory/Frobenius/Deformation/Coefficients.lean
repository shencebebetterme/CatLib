/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:36:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.LineCriterion

/-! # Matrix coefficients of subquotients
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module
variable {G H K V W D : Type} [Group G] [Group H] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype D] [DecidableEq D] {L : MRep G D K}
    {ρ : Representation K G V} {τ : Representation K G W} {j : H →* G}

/-- The matrix coefficients of the representation are in the span of the
entries of the original system. This condition passes to subquotients
without assuming an equivariant splitting. -/
def Coefficients (L : MRep G D K) (ρ : Representation K G V) : Prop :=
  ∃ q : Matrix D D K →ₗ[K] End K V, ∀ x, q (L x) = ρ x

theorem Coefficients.frame (L : MRep G D K) :
    Coefficients L (LinearMap.toMatrixAlgEquiv'.symm.toMonoidHom.comp L) :=
  ⟨LinearMap.toMatrixAlgEquiv'.symm.toLinearMap,fun _ => rfl⟩

theorem Coefficients.through (c : Coefficients L ρ) (i : W →ₗ[K] V) (p : V →ₗ[K] W)
    (e : ∀ g, p ∘ₗ ρ g ∘ₗ i = τ g) : Coefficients L τ := by
  obtain ⟨q,a⟩ := c
  let r : Matrix D D K →ₗ[K] End K W := {
    toFun M := p ∘ₗ q M ∘ₗ i
    map_add' x y := by ext z; simp
    map_smul' x y := by ext z; simp }
  exact ⟨r,fun x => by change p ∘ₗ q (L x) ∘ₗ i = _; rw [a,e]⟩

theorem Coefficients.sub (c : Coefficients L ρ) (S : Subrepresentation ρ) :
    Coefficients L S.toRepresentation := by
  obtain ⟨p,r⟩ := S.toSubmodule.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.toSubmodule.subtype_injective)
  refine c.through S.toSubmodule.subtype p fun g => LinearMap.ext fun x => ?_
  exact DFunLike.congr_fun r (S.toRepresentation g x)

theorem Coefficients.quotient (c : Coefficients L ρ) (S : Subrepresentation ρ) :
    Coefficients L S.quotient := by
  obtain ⟨i,r⟩ := S.toSubmodule.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr S.toSubmodule.mkQ_surjective)
  refine c.through i S.toSubmodule.mkQ fun g => LinearMap.ext fun x => ?_
  exact (S.quotient_apply_mk g (i x)).symm.trans (congrArg (S.quotient g) (DFunLike.congr_fun r x))

theorem Coefficients.comp (c : Coefficients L ρ) (j : H →* G) :
    Coefficients (L.comp j) (ρ.comp j) := by
  obtain ⟨q,e⟩ := c
  exact ⟨q,fun h => e _⟩

theorem Coefficients.pow (c : Coefficients L ρ) {g : G} {n : ℕ} (p : L g ^ n = 1) :
    ρ g ^ n = 1 := by
  obtain ⟨q,e⟩ := c
  rw [← map_pow,← e,map_pow,p,← map_one L,e,map_one]

end CatLib.Frobenius.Deformation
