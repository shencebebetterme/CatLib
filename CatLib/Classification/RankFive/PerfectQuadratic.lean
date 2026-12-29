/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:42:52 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectIntegrality
public import CatLib.Classification.RankFive.Quadratic.ThreeObstruction
public import CatLib.Classification.RankFive.Quadratic.IndicatorTrace

/-!
# The quadratic case of perfect rank five

This proves the exclusion in Proposition 12.1 of Sébastien Palcoux,
*Grothendieck rings of complex fusion categories, rank 5*, §12,
pp. 21–24. The two Perron characters have three complementary rows.
With a second irrational codegree orbit we use the joint conductor
estimate. In the rational case the discriminants of the column
moments replace the global squareclass argument. In both cases the
last profile is incompatible with the second Frobenius–Schur vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector
open FusionCenter Quadratic
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A perfect pseudo-unitary category of rank five
cannot have quadratic intrinsic dimension field. -/
theorem perfect_quadratic_impossible (rank : Fintype.card (SimpleClass C) = 5)
    (pu : IsPseudoUnitary C) (perfect : Subsingleton (Skeleton C)ˣ)
    (deg : Module.finrank ℚ (dimensionField C) = 2) : False := by
  have irr := perfect_not_weaklyIntegral rank perfect deg.ge
  obtain ⟨S⟩ := frame_exists rank pu perfect irr deg
  obtain ⟨p,hs,hp⟩ := pu.existsUnique_positivePivot.exists
  let := Fintype.ofEquiv _ (rowEquiv rank)
  have b := S.bounds p hs hp
  have rat : ∀ ρ ∈ S.rest, S.τ (dualCodegree ρ) = dualCodegree ρ := by
    intro ρ h
    by_contra e
    obtain ⟨B⟩ := Frame.second_of_irrational h e
    exact B.impossible p hs hp b
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  have uniq : ∀ χ ∈ S.rest, ∀ ψ ∈ S.rest, χ ≠ ψ →
      dualCodegree χ = 3 → dualCodegree ψ = 3 → False := by
    intro χ a ψ c ne hx hy
    obtain ⟨ξ,T⟩ := Frame.complete a c ne
    exact T.no_double p hs hp hx hy
  obtain ⟨χ,ψ,ξ,T,h,g,k,c,m,n⟩ := S.rational_survivor b.projection rat uniq
    (S.rational_inert p hs hp b.projection rat)
  exact T.no_four_five_five p hs hp h g k c m n b

end CatLib.RankFive
