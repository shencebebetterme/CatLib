/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:36:02 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RealizeCenterProduct
public import CatLib.FusionCategory.Grading.PicardCenter

/-!
# Multiplication systems realizing prescribed center comparisons

For any chosen monoidal maps `T_g ∘ T_h ≅ T_(gh)` one can change just
the binary pairings of a Brauer–Picard multiplication so that sliding a
central object across a product computes those exact maps. In particular,
`O₃ = 0` supplies binary products with associative center comparisons.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §§5, 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    (P : PicardMultiplication k G C)

/-- On `M_g` central objects travel from left to right by `T_(g⁻¹)`. -/
def translationFor (g : G) : CentralTranslationComparison (P.piece g).carrier
    (P.centerRepresentatives.F g⁻¹ ⋙ CenterOpposite.functor C) := by
  refine Classical.choice (((P.hasInverse g).isomorphic_iff_translation _).mp ?_)
  apply (BraidedAutEquivClass.of_eq_iff (F := (P.hasInverse g).centerEquivalence)
    (G := P.centerRepresentatives.T g⁻¹)).mp
  rw [P.centerRepresentatives.represents, map_inv]
  change _ = ((BraidedAutEquivClass.of (P.hasInverse g).centerEquivalence)⁻¹)⁻¹
  rw [inv_inv]

variable (t : P.centerRepresentatives.Comparisons)

/-- A system of pairings realizes `t` when all products compute the given
maps `T_(h⁻¹) ∘ T_(g⁻¹) ≅ T_((gh)⁻¹)` on pure tensors. -/
def RealizesComparisons : Prop :=
  ∀ g h, (P.product g h).Realizes (P.translationFor g) (P.translationFor h)
    (P.translationFor (g*h)) (t.atProduct h⁻¹ g⁻¹ (g*h)⁻¹ (mul_inv_rev g h).symm)

/-- Rechoose the products, leaving every bimodule and both of its actions
unchanged. The new product in each pair of degrees is again universal. -/
def realizing : PicardMultiplication k G C where
  piece := P.piece
  one := P.one
  product g h := ((P.product g h).exists_realizing_product (P.translationFor g) (P.translationFor h)
    (P.translationFor (g*h)) (t.atProduct h⁻¹ g⁻¹ (g*h)⁻¹ (mul_inv_rev g h).symm)
    (P.hasInverse (g*h))).choose

@[simp] theorem realizing_piece : (P.realizing t).piece = P.piece := rfl

/-- The new system computes the prescribed comparisons on every central
object and every pair of module objects. -/
theorem realizing_spec : (P.realizing t).RealizesComparisons t :=
  fun g h => ((P.product g h).exists_realizing_product (P.translationFor g) (P.translationFor h)
    (P.translationFor (g*h)) (t.atProduct h⁻¹ g⁻¹ (g*h)⁻¹ (mul_inv_rev g h).symm)
    (P.hasInverse (g*h))).choose_spec

/-- With `O₃ = 0`, the binary products can be chosen to realize a coherent
system of center isomorphisms. -/
theorem exists_realization_of_obstruction₃_eq_zero (h : P.obstruction₃ = 0) :
    ∃ t : P.centerRepresentatives.Comparisons,
      t.Associative ∧ (P.realizing t).RealizesComparisons t := by
  obtain ⟨t, ht⟩ := P.obstruction₃_eq_zero_iff.mp h
  exact ⟨t,ht,P.realizing_spec t⟩

end CatLib.PicardMultiplication
