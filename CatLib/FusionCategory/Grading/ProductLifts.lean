/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:24:09 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardCoherence
public import CatLib.FusionCategory.Grading.PicardObstruction

/-!
# From associative bimodule products to lifts of the action on the center

Fix the categories `M_g` and both their actions. Vary the universal pairings
`M_g ⊠ M_h ≃ M_(gh)`, imposing balanced reassociability but no pentagon.
They determine the comparison isomorphisms on the center uniquely, and
every coherent lift is obtained in this way up to isomorphism.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§8, especially Theorems 8.4 and 8.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {k G : Type u} [Field k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B] (P : PicardMultiplication k G B)

/-- All universal pairings on the same bimodule categories. -/
abbrev Pairings := ∀ g h, BimoduleTensorProduct.{u,u+1} k B B B
    (P.piece g).carrier (P.piece h).carrier (P.piece (g*h)).carrier

/-- Replace the pairings without changing any piece or action. -/
def withProducts (m : P.Pairings) : PicardMultiplication k G B := { P with product := m }

/-- Associative systems of products, before choosing reassociation maps. -/
abbrev AssociativeProducts := {m : P.Pairings // (P.withProducts m).HasReassociation}

variable [IsAlgClosed k] [CharZero k] {P}

/-- Determine all comparison maps by their values on inverse degrees,
allowing the output index to be rewritten by `(gh)⁻¹ = h⁻¹g⁻¹`. -/
theorem comparisons_ext {t s : P.centerRepresentatives.Comparisons}
    (h : ∀ g l, t.atProduct l⁻¹ g⁻¹ (g*l)⁻¹ (mul_inv_rev g l).symm =
      s.atProduct l⁻¹ g⁻¹ (g*l)⁻¹ (mul_inv_rev g l).symm) : t = s := by
  have he : t.iso = s.iso := by
    funext a b
    obtain ⟨l,rfl⟩ := inv_surjective a
    obtain ⟨g,rfl⟩ := inv_surjective b
    apply Iso.ext
    apply (cancel_mono (eqToIso (congrArg P.centerRepresentatives.F
      (mul_inv_rev g l).symm)).hom).mp
    exact congrArg Iso.hom (h g l)
  cases t
  cases s
  congr

/-- The value on each pure tensor determines the full center comparison. -/
theorem RealizesComparisons.unique {t s : P.centerRepresentatives.Comparisons}
    (h : P.RealizesComparisons t) (j : P.RealizesComparisons s) : t = s :=
  comparisons_ext (P := P) fun g l =>
    Iso.ext ((h g l).intertwines.unique (P.hasInverse _) (j g l).intertwines)

/-- The center multiplication determined by the given products. -/
def productComparison (P : PicardMultiplication k G B) : P.centerRepresentatives.Comparisons :=
  P.exists_realized_comparisons.choose

theorem realizes_productComparison (P : PicardMultiplication k G B) :
    P.RealizesComparisons P.productComparison :=
  P.exists_realized_comparisons.choose_spec

namespace AssociativeProducts
variable (m : P.AssociativeProducts)

/-- The center comparisons on the original group `G`. -/
abbrev comparison : P.centerRepresentatives.Comparisons :=
  (P.withProducts m.val).productComparison

theorem realizes : (P.withProducts m.val).RealizesComparisons m.comparison :=
  (P.withProducts m.val).realizes_productComparison

theorem associative : m.comparison.Associative :=
  m.realizes.associative_iff_compatible.mpr m.property

/-- Lift the indexing universe to that used in group cohomology. -/
def coherent : P.liftedRepresentatives.Coherent :=
  ⟨{ iso := fun g h => m.comparison.iso g.down h.down
     monoidal := fun g h => m.comparison.monoidal g.down h.down },
   fun a b c => m.associative a.down b.down c.down⟩

/-- Every coherent multiplication is realized on the prescribed pieces. -/
theorem coherent_surjective (P : PicardMultiplication k G B) :
    Function.Surjective (coherent (P := P)) := by
  intro n
  let t : P.centerRepresentatives.Comparisons := {
    iso g h := n.val.iso (.up g) (.up h)
    monoidal g h := n.val.monoidal (.up g) (.up h) }
  have a : t.Associative := fun x y z => n.property (.up x) (.up y) (.up z)
  let m : P.AssociativeProducts := ⟨(P.realizing t).product,
    (P.realizing_spec t).associative_iff_compatible.mp a⟩
  have h : m.comparison = t := m.realizes.unique (P.realizing_spec t)
  refine ⟨m,Subtype.ext ?_⟩
  change ({ iso := fun g h => m.comparison.iso g.down h.down
            monoidal := fun g h => m.comparison.monoidal g.down h.down } :
    P.liftedRepresentatives.Comparisons) = n.val
  rw [h]

/-- The isomorphism class of the coherent braided action induced by `m`. -/
def liftClass : LiftClasses P.liftedClass_multiplicative.centerHom :=
  Quotient.mk _ m.coherent.lift

theorem liftClass_surjective (P : PicardMultiplication k G B) :
    Function.Surjective (liftClass (P := P)) := by
  intro x
  refine Quotient.inductionOn x fun L => ?_
  obtain ⟨m,h⟩ := coherent_surjective P (L.onRepresentatives P.liftedRepresentatives)
  refine ⟨m,?_⟩
  rw [liftClass, h]
  exact Quotient.sound (L.onRepresentatives_isomorphic P.liftedRepresentatives)

end AssociativeProducts

/-- The first obstruction is exactly the obstruction to choosing universal
products with balanced reassociations on the fixed pieces. -/
theorem obstruction₃_eq_zero_iff_associativeProducts (P : PicardMultiplication k G B) :
    P.obstruction₃ = 0 ↔ Nonempty P.AssociativeProducts := by
  rw [P.obstruction₃_eq_zero_iff]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨⟨(P.realizing t).product,(P.realizing_spec t).associative_iff_compatible.mp h⟩⟩
  · rintro ⟨m⟩
    exact ⟨m.comparison,m.associative⟩

end CatLib.PicardMultiplication
