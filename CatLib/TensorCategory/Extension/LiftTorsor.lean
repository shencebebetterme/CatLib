/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:22:49 +08:00
-/
module

public import CatLib.TensorCategory.Extension.LiftClasses

/-! # The intrinsic torsor of categorical lifts

The ratio between two categorical lifts gives coordinates in
`H²(G, Aut⊗(𝟭 C))`. The torsor translation by a cocycle `j` is realized
on the original action functors by replacing `μ(g,h)` with
`j(g,h) ∘ μ(g,h)`. We prove this formula before passing to any
particular identification of the coefficient group.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C] {G : Type (max u v)} [Group G]
  {ρ : G →* BraidedAutEquivClass k C}

/-- Twisting both multiplication maps by the same two-cochain preserves the
intertwining square, by naturality of each tensor automorphism `j(a,b)`. -/
theorem Representatives.Change.Square.twist {R S : Representatives ρ} {u : R.Change S}
    {m : R.Comparisons} {n : S.Comparisons} (h : u.Square m n) (j : G → G → TensorIdentityAut C) :
    u.Square (m.twist j) (n.twist j) := by
  intro a b X
  rw [m.related_twist j a b X, n.related_twist j a b X, Category.assoc,
    ← (j a b).naturality ((u.iso (a*b)).hom.app X), ← Category.assoc, h a b X]
  simp only [Category.assoc]

namespace Lift
variable (L : Lift ρ) {j : G → G → TensorIdentityAut C}

/-- Twist the original comparisons of a lift by `j`, keeping its action functors. -/
def twist (hj : IsTwistedTwoCocycle (coefficients ρ) j) : Lift ρ :=
  let m : L.representatives.Coherent := ⟨L.comparisons,L.associative⟩
  (m.twist hj).lift

/-- Explicitly, the new comparison is the old one followed by `j(g,h)`. -/
theorem twist_comparison (hj : IsTwistedTwoCocycle (coefficients ρ) j)
    (a b : G) (X : C) :
    ((L.twist hj).comparisons.iso a b).hom.app X =
      (L.comparisons.iso a b).hom.app X ≫ (j a b).app ((L.representatives.F (a*b)).obj X) :=
  L.comparisons.related_twist j a b X

/-- Twisting commutes up to isomorphism with replacing the action functors. -/
theorem twist_isomorphic (R : Representatives ρ) (hj : IsTwistedTwoCocycle (coefficients ρ) j) :
    ((L.onRepresentatives R).twist hj).lift.Isomorphic (L.twist hj) := by
  let u := R.change L.representatives
  let w : ((L.onRepresentatives R).twist hj).lift.representatives.Change
      (L.twist hj).representatives := { iso := u.iso, monoidal := u.monoidal }
  exact ⟨w,(u.square_pull L.comparisons).twist j⟩

/-- Twisting an action by `j` realizes the cohomology class `[j]`. -/
theorem classification_twist (hj : IsTwistedTwoCocycle (coefficients ρ) j) :
    L.classification (Quotient.mk (isomorphism ρ) (L.twist hj)) = hj.cohomologyClass := by
  let R := BraidedAutEquivClass.representatives ρ
  have eq : R.realizationEquiv (Quotient.mk _ ((L.onRepresentatives R).twist hj)) =
      Quotient.mk (isomorphism ρ) (L.twist hj) := Quotient.sound (L.twist_isomorphic R hj)
  rw [← eq, classification, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (L.onRepresentatives R).coordinate_twist hj

/-- A relative coordinate is unchanged if one replaces its origin by an
isomorphic action. -/
theorem classification_eq {M : Lift ρ} (e : L.Isomorphic M) :
    L.classification = M.classification := by
  apply Equiv.ext
  intro x
  refine Quotient.inductionOn x fun N => ?_
  have eq : Quotient.mk (isomorphism ρ) L = Quotient.mk _ M := Quotient.sound e
  rw [← L.classification_add M N, ← eq, classification_self, zero_add]

/-- Coordinates based at any isomorphism class of categorical actions. -/
def chart (x : LiftClasses ρ) :
    LiftClasses ρ ≃ groupCohomology (twistedCoefficients (coefficients ρ)) 2 :=
  Quotient.liftOn x classification (fun M _ e => M.classification_eq e)

@[simp] theorem chart_mk :
    chart (Quotient.mk (isomorphism ρ) L) = L.classification := rfl

theorem chart_add (x y z : LiftClasses ρ) : chart x y + chart y z = chart x z := by
  refine Quotient.inductionOn x fun L => ?_
  refine Quotient.inductionOn y fun M => ?_
  exact Quotient.inductionOn z fun N => L.classification_add M N

@[simp] theorem chart_self (x : LiftClasses ρ) : chart x x = 0 :=
  Quotient.inductionOn x classification_self

/-- The torsor structure uses the witness `L` only for nonemptiness. The
coordinate defining `ξ +ᵥ x` has origin `x` itself. -/
@[instance_reducible] def torsor :
    AddTorsor (groupCohomology (twistedCoefficients (coefficients ρ)) 2) (LiftClasses ρ) where
  nonempty := ⟨Quotient.mk _ L⟩
  vadd ξ x := (chart x).symm ξ
  vsub x y := chart y x
  zero_vadd x := (chart x).symm_apply_eq.mpr (chart_self x).symm
  add_vadd ξ η x := by
    change (chart x).symm (ξ + η) = (chart ((chart x).symm η)).symm ξ
    apply (chart x).injective
    rw [Equiv.apply_symm_apply, ← chart_add x ((chart x).symm η), Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, add_comm]
  vsub_vadd' x y := (chart y).symm_apply_apply x
  vadd_vsub' ξ x := (chart x).apply_symm_apply ξ

/-- The torsor action is precisely the comparison twist on actual lifts. -/
theorem vadd_mk (M : Lift ρ) (hj : IsTwistedTwoCocycle (coefficients ρ) j) :
    letI := L.torsor
    hj.cohomologyClass +ᵥ Quotient.mk (isomorphism ρ) M =
      Quotient.mk (isomorphism ρ) (M.twist hj) :=
  M.classification.symm_apply_eq.mpr (M.classification_twist hj).symm

end Lift
end CatLib.BraidedAutEquivClass
