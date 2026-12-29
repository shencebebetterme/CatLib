/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:00:36 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Restriction
public import CatLib.Classification.RankFour.RepA4.Rigidity
public import CatLib.FusionCategory.Center.TransverseSimples
public import CatLib.FusionCategory.Center.UnitHalfBraiding
import CatLib.FusionCategory.NearIntegral.Complement
import CatLib.FusionCategory.Finiteness.Pivotal

/-! # The forgetful functor on invertibles of the center of an A₄ realization

The tensor unit has a unique half-braiding, by the full tensor square
of the three-dimensional simple. Thus forgetting the center is fully
faithful on the pointed part. One generator in its image suffices to
obtain all three lines.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory Finset FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "T" => RankFour.Model.repA4.table
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
open ClosedSimpleClasses TensorIdentityAut
attribute [local instance] ClosedSimpleClasses.fusionCategory

include h

theorem central_unit {Z : Center C} (j : Z.1 ≅ 𝟙_ C) : Nonempty (Z ≅ 𝟙_ (Center C)) := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨s,⟨a⟩⟩ := exists_centralUnit Z j
  obtain ⟨p,_⟩ := BalancedCover.spherical_of_weaklyIntegral C
    (IsIntegralFusion.isWeaklyIntegral ℂ (integral h))
  obtain rfl : s = 1 := p.parameterize.injective ((unique_pivot h).elim _ _)
  exact ⟨a ≪≫ centralUnitOneIso⟩

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
set_option quotPrecheck false
local notation "P" => invertibles ℂ (Center C)
local notation "F" => (P).property.ι ⋙ Center.forget C

theorem pointed_forget_full : (F).Full := by
  apply fullOn_iff.mp
  apply (transversal_iff_fullOn ℂ (P).isTensor).mp
  apply (transversal_iff_simple ℂ (P)).mpr
  intro i hi ne
  by_contra nz
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have inv : IsTensorInvertible i.rep := hi
  let : Simple i.rep.1 := (inv.map (Center.forget C)).simple
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
  let := isIso_of_hom_simple hf
  obtain ⟨a⟩ := central_unit h (Z := i.rep) (asIso f)
  exact ne (SimpleClass.eq_of_iso (a ≪≫ (fusionUnitClassRepIso ℂ).symm))

theorem pointed_forget_image (ff : (F).FullyFaithful) :
    FusionImage.classes ℂ (F) ff = invertibles ℂ C := by
  let S := FusionImage.classes ℂ (F) ff
  refine le_antisymm (fun i hi => FusionImage.image_invertible (F) ff
    (invertibles_pointed ℂ (Center C)) i hi) ?_
  obtain ⟨b,ib,⟨j⟩⟩ := Gram.central_generator h
  have g : S.mem (e 2) := ⟨⟨b.rep,((P).simple_rep b).mpr ib⟩,⟨j⟩⟩
  have k : S.mem (e 3) := by
    apply S.mul _ _ _ g g
    change categoryTable ℂ e 2 2 3 ≠ 0
    rw [h]
    decide
  intro i hi
  obtain ⟨l,rfl⟩ := e.surjective i
  have n := (invertible_iff h _).mp hi
  change S.mem (e l)
  fin_cases l
  · change S.mem (e 0)
    rw [Gram.unit h]
    exact S.unit
  · exact False.elim (n rfl)
  · exact g
  · exact k

theorem central_pointed_mass : (P).fpDim = 3 := by
  let := pointed_forget_full h
  let ff := Functor.FullyFaithful.ofFullyFaithful (F)
  let := SimpleClass.fintype ℂ (P).Category
  exact (FusionImage.fpDim ℂ (F) ff).symm.trans
    ((congrArg ClosedSimpleClasses.fpDim (pointed_forget_image h ff)).trans (pointed_mass h))

end CatLib.RankFour.RepA4
