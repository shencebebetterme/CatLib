/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:33:28 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Gauge

/-! # The associator on homogeneous lines

On homogeneous lines of degrees a,b,c, the twisted associator is ω(a,b,c) times
the ordinary convolution associator. This computes the morphism on the whole
tensor product of the three lines.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory CategoryTheory.MonoidalCategory
universe u
variable {G k : Type u} [Group G] [Field k]
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive

/-- On k_a ⊗ k_b ⊗ k_c the two associators satisfy α^ω = ω(a,b,c) • α. -/
theorem twistAssociator_lines (ω : G → G → G → kˣ) (a b c : G) :
    (twistAssociator ω (line k a).obj (line k b).obj (line k c).obj).hom =
      (ω a b c : k) • (α_ (line k a).obj (line k b).obj (line k c).obj).hom := by
  apply leftTriple_ext
  intro i j l x y z
  dsimp only
  by_cases ha : a = i
  · subst i
    by_cases hb : b = j
    · subst j
      by_cases hc : c = l
      · subst l
        change _ = (ω a b c : k) • ((α_ (line k a).obj (line k b).obj (line k c).obj).hom.app _ _)
        simp only [twistAssociator_hom_pureTensor, associator_hom_pureTensor]
      · simp [@Subsingleton.elim _ (line_off k hc) z 0]
    · simp [@Subsingleton.elim _ (line_off k hb) y 0]
  · simp [@Subsingleton.elim _ (line_off k ha) x 0]

end CatLib.GradedVec
