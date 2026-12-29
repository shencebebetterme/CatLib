/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:31:48 +08:00
-/
module

public import CatLib.Classification.Modular.RuleClasses
public import CatLib.Classification.RankTwo.SphericalCover.SphericalCoverDimensionsDescent
public import CatLib.Classification.RankThree.Classification
public import CatLib.TensorCategory.Ribbon.Spherical

/-!
# Forgetting the choice of ribbon in ranks two and three

Sphericality supplies a ribbon, and nondegeneracy makes it modular.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularRankModel
open CategoryTheory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u
variable {n : ℕ}

/-- If every nondegenerate braiding admits a ribbon, its class has
a modular representative with that same braiding. -/
def underlyingBraidedEquiv
    (h : ∀ P : BraidedRankModel.Nondegenerate.{u,0} n, Nonempty (RibbonStructure P.val.carrier)) :
    BraidedClasses.{u} n ≃ BraidedRankModel.Nondegenerate.Classes.{u,0} n := by
  apply quotientEquivOfCover _ _ toNondegenerate (fun _ _ => Iff.rfl)
  intro P
  obtain ⟨r⟩ := h P
  let := PremodularCategory.ofRibbon ℂ r
  let := SimpleClass.fintype ℂ P.val.carrier
  have hr : Fintype.card (SimpleClass P.val.carrier) = n := by
    rw [← Nat.card_eq_fintype_card,P.val.rank]
  exact ⟨{ carrier := P.val.carrier
           modular := ModularFusionCategory.ofModular ℂ (r.isModular_of_isMugerNondegenerate ℂ P.property)
           numbering := (Fintype.equivFinOfCardEq hr).symm },⟨LinearBraidedEquivalence.refl⟩⟩

theorem exists_ribbon_small (lo : 2 ≤ n) (hi : n ≤ 3) (P : BraidedRankModel n) :
    Nonempty (RibbonStructure P.carrier) := by
  let := SimpleClass.fintype ℂ P.carrier
  have r := P.rank
  rw [Nat.card_eq_fintype_card] at r
  have sph : AdmitsSphericalStructure P.carrier := by
    interval_cases n
    · exact RankTwo.SphericalCover.rankTwo_admits_spherical r
    · exact RankThree.category_admits_spherical r
  obtain ⟨p,hp⟩ := sph
  exact ⟨ribbonOfSphericalPivot ℂ p hp⟩

def nondegenerateEquiv (lo : 2 ≤ n) (hi : n ≤ 3) :
    BraidedClasses.{u} n ≃ BraidedRankModel.Nondegenerate.Classes.{u,0} n :=
  underlyingBraidedEquiv (fun P => exists_ribbon_small lo hi P.val)

end CatLib.ModularRankModel
