/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:18:53 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.PointedComplement
public import CatLib.FusionCategory.SuperWitt.TransparentSimples
public import CatLib.FusionCategory.Deligne.Swap

/-! # Splitting off the odd line in a pointed slightly degenerate category
(EGNO 9.15.4(ii)) -/

@[expose] public section
noncomputable section
namespace CatLib.SuperCenter
open CategoryTheory MonoidalCategory PointedBraiding
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
section Even
variable {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (B : SuperCenter k C) (pt : IsPointedTensorCategory (C := C))
local notation "G" => (Skeleton C)ˣ
local notation "T" => Multiplicative (ZMod 2)

/-- The even subcategory is nondegenerate because the only transparent
simples are the unit and the odd line, and the odd line is excluded by
the sign character. -/
theorem even_nondegenerate (χ : G →* T) (odd : χ B.oddClass = Multiplicative.ofAdd 1) :
    IsMugerNondegenerate (evenClasses (k := k) pt χ).Category := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let S := evenClasses (k := k) pt χ
  apply S.nondegenerate_iff_inf_centralizer.mpr
  apply le_antisymm _ (ClosedSimpleClasses.trivial_le _)
  intro i hi
  have test : B.F.essImage i.rep := (B.even_centralizer_test pt χ odd i.rep).mpr
    fun V => (hi.2 V.obj V.property).symm
  rcases B.simple_iso_unit_or_odd i.rep ((B.transparent _).mp test) with e | e
  · exact i.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr e)
  · have same : simpleClassEquivTensorUnits pt i = B.oddClass := by
      apply Units.ext
      exact toSkeleton_eq_toSkeleton_iff.mpr e
    have bad : χ (simpleClassEquivTensorUnits pt i) = 1 := hi.1
    rw [same,odd] at bad
    exact False.elim ((by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) bad)

end Even

section Product
variable {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (B : SuperCenter k C) (pt : IsPointedTensorCategory (C := C))
open DeligneTensorProduct
attribute [local instance] fusionProductCategory

include B pt in
/-- The componentwise braided Deligne product of
sVec with the nondegenerate pointed complement is linearly braided equivalent to C. -/
theorem exists_pointed_factorization :
    ∃ S : ClosedSimpleClasses k C,
      letI := BraidedFusionCategory.ofExisting k S.Category
      IsMugerNondegenerate S.Category ∧ IsPointedTensorCategory (C := S.Category) ∧
      Nonempty (LinearBraidedEquivalence k (FusionProduct k (SVec k) S.Category) C) := by
  obtain ⟨χ,odd⟩ := B.exists_sign pt
  let S := evenClasses (k := k) pt χ
  let := BraidedFusionCategory.ofExisting k S.Category
  have nd := B.even_nondegenerate pt χ odd
  exact ⟨S,nd,pointed_subcategory pt S,
    ⟨(braidedSwap k (SVec k) S.Category).trans (FusionImage.braidedEquivalence k S.property.ι B.F
      S.property.fullyFaithfulι B.ff (B.even_centralizer_test pt χ odd) nd)⟩⟩

end Product
end CatLib.SuperCenter
