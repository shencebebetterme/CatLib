/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:06:59 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Hom
public import CatLib.FusionCategory.SuperWitt.Simple.FactorIntervals
public import CatLib.FusionCategory.Witt.Presentation

/-! # Fusion subcategories missing the transparent odd line

In a slightly degenerate braided fusion category without nontrivial
Tannakian subcategories, a fusion subcategory that misses the odd line
is nondegenerate. The factors obtained by intersecting it with the
s-simple factors of its saturation are ordinary nondegenerate simple
categories. Splitting off one such factor gives a Deligne product with
its internal centralizer.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1400000

variable (X : Model ℂ) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C
variable {S T : ClosedSimpleClasses ℂ X.C}

omit [Fintype (SimpleClass X.C)] in
theorem inf_center_of_not_le (n : ¬ E ≤ S) : S ⊓ E = ⊥ :=
  X.center_isAtom.2 _ (lt_of_le_of_ne inf_le_right fun e => n (e.ge.trans inf_le_left))

/-- In the absence of the central fermion every restricted factor is
an atom of the whole ambient lattice. -/
theorem restrict_factor_isAtom (n : ¬ E ≤ S) (t : T ∈ factors X (S ⊔ E)) :
    IsAtom (S ⊓ T) := by
  refine ⟨fun h => restrict_factor_nonpointed X t (h.le.trans bot_le),fun {U} lt => ?_⟩
  have e := inf_center_of_not_le X n
  exact ((restrict_factor_simple X t U (e.le.trans bot_le) lt.le).resolve_right lt.ne).trans e

variable (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C)
include nt

theorem nondegenerate_iff_not_contains_center (S : Sub) :
    IsMugerNondegenerate S.Category ↔ ¬ E ≤ S := by
  rw [nondegenerate_iff_inf_centralizer,meet_inherited X nt,← bottom_eq_trivial]
  exact ⟨fun e l => X.center_isAtom.1 ((inf_eq_right.mpr l).symm.trans e),
    inf_center_of_not_le X⟩

/-- An actual nondegenerate model with the inherited braiding. -/
def ordinaryPiece (n : ¬ E ≤ S) : Witt.Model ℂ :=
  Witt.ofCategory ℂ S.Category ((nondegenerate_iff_not_contains_center X nt S).mpr n)

/-- The scalar extension of each nondegenerate subcategory is its
saturation, also on Witt classes. -/
theorem ordinary_baseChange (n : ¬ E ≤ S) :
    baseChange ℂ (Witt.classOf (ordinaryPiece X nt n)) = pieceClass X nt (S ⊔ E) := by
  rw [baseChange_classOf,pieceClass_eq X nt le_sup_right]
  exact of_equivalence (X.saturationEquivalence ((nondegenerate_iff_not_contains_center X nt S).mpr n))

/-- The ordinary decomposition. `Witt.Product.factorization` identifies
the tensor functor from any chosen Deligne model with this category. -/
def ordinarySplit (n : ¬ E ≤ S) (l : T ≤ S) :
    Witt.Product (ordinaryPiece X nt (S := T) (fun h => n (h.trans l)))
      (ordinaryPiece X nt (S := S ⊓ T.centralizer) (fun h => n (h.trans inf_le_left)))
      (ordinaryPiece X nt n) where
  F := (braidedInclusion l).F
  G := (braidedInclusion inf_le_left).F
  ff := (braidedInclusion l).ff
  gg := (braidedInclusion inf_le_left).ff
  centralizer := braidedInclusion_centralizer l

/-- The ordinary Witt class when the subcategory misses the fermion.
The terms on the right are the pointed part and the intersections with
the s-simple factors of its saturation. -/
theorem ordinary_decomposition (n : ¬ E ≤ S) :
    Witt.classOf (ordinaryPiece X nt n) =
      Witt.classOf (ordinaryPiece X nt (S := S ⊓ P) (fun h => n (h.trans inf_le_left))) +
      ∑ T ∈ factors X (S ⊔ E),
        Witt.classOf (ordinaryPiece X nt (S := S ⊓ T) (fun h => n (h.trans inf_le_left))) := by
  let μ (R : Sub) : WittGroup ℂ :=
    if r : ¬ E ≤ R then Witt.classOf (ordinaryPiece X nt r) else 0
  have val (R : Sub) (l : R ≤ S) : μ R =
      Witt.classOf (ordinaryPiece X nt (S := R) (fun h => n (h.trans l))) :=
    dite_eq_left (fun h => n (h.trans l))
  have e := sum_over_subcategory X nt S μ (by
    intro R U l _ b
    rw [val U (b.trans l),val _ (inf_le_left.trans l),val R l]
    exact (ordinarySplit X nt (fun h => n (h.trans l)) b).add)
  rw [val S le_rfl,val (S ⊓ P) inf_le_left] at e
  refine e.symm.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun T _ => ?_))
  exact val _ inf_le_left

end CatLib.SuperWitt
