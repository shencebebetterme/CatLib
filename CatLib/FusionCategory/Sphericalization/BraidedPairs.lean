/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:36:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Braided
public import CatLib.FusionCategory.Center.BraidedPairS
public import CatLib.FusionCategory.Sphericalization.SignedCharacterProjector

/-!
# Paired central lifts of simple objects in the sphericalization

Every object downstairs has a normalized lift. A morphism between two
pairs of braided lifts therefore descends to a central morphism downstairs.
For a nondegenerate braiding this detects simplicity and separates the
pairs indexed by the underlying simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center Frobenius.coverBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "D" => Cover C
local notation "I" => SimpleClass C

/-- Centrality of a map of paired lifts survives forgetting the normalized lifts. -/
def descendPairHom (X Y U V : D) :
    (braidedPairLift X Y ⟶ braidedPairLift U V) →ₗ[ℂ]
      (braidedPairLift X.obj Y.obj ⟶ braidedPairLift U.obj V.obj) where
  toFun f := ⟨f.f.1,fun Z => congrArg Subtype.val (f.comm ⟨Z,lift C Z⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem descendPairHom_injective (X Y U V : D) :
    Function.Injective (descendPairHom X Y U V) := by
  intro f g h
  exact Center.Hom.ext (Subtype.ext (congrArg Center.Hom.f h))

variable (C)

/-- The central object indexed by the simple downstairs. -/
def signedPair (i : I) : Center D :=
  braidedPairLift (positive C i) (positive C (fusionDualClass ℂ i))

/-- Its underlying object is the product of the lift and its dual. -/
def signedPairUnderlying (i : I) :
    (signedPair C i).1 ≅ positive C i ⊗ (positive C i)ᘁ :=
  Iso.refl _ ⊗ᵢ signedObjectDual C false i

variable {C} (nd : IsMugerNondegenerate C)

include nd in
theorem signedPair_hom_le (i j : I) :
    Module.finrank ℂ (signedPair C i ⟶ signedPair C j) ≤ if i = j then 1 else 0 := by
  have b := LinearMap.finrank_le_finrank_of_injective
    (descendPairHom_injective (positive C i) (positive C (fusionDualClass ℂ i))
      (positive C j) (positive C (fusionDualClass ℂ j)))
  apply b.trans
  change Module.finrank ℂ ((Center.ofBraided C).obj i.rep ⊗
    reverseBraided.obj (fusionDualClass ℂ i).rep ⟶ (Center.ofBraided C).obj j.rep ⊗
    reverseBraided.obj (fusionDualClass ℂ j).rep) ≤ _
  rw [Nondegenerate.braidedPair_hom_finrank ℂ nd]
  by_cases e : i = j
  · simp [e]
  · simp [e,Ne.symm e]

theorem signedPair_vacuum (i : I) :
    Module.finrank ℂ (𝟙_ D ⟶ (signedPair C i).1) = 1 := by
  let X := positive C i
  let : Simple X := Simple.of_iso (positiveRepIso C i).symm
  rw [(Linear.homCongr ℂ (Iso.refl _) (signedPairUnderlying C i)).finrank_eq,
    ← (tensorRightHomLinearEquiv ℂ (𝟙_ D) X (Xᘁ : D) X).finrank_eq,
    (Linear.homCongr ℂ (λ_ X) (Iso.refl X)).finrank_eq]
  exact finrank_endomorphism_simple_eq_one ℂ X

include nd in
theorem signedPair_simple (i : I) : Simple (signedPair C i) := by
  apply (IsMultifusionCategory.semisimple (k := ℂ) _).simple_of_end_finrank_one ℂ
  refine Nat.le_antisymm (by simpa using signedPair_hom_le nd i i) ?_
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨𝟙 _,fun z => ?_⟩
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (𝟙_ D ⟶ (signedPair C i).1) by rw [signedPair_vacuum]; decide)
  apply hf
  have eq : 𝟙 (signedPair C i).1 = 0 := congrArg Center.Hom.f z
  simpa using congrArg (fun g => f ≫ g) eq

def signedLabel (i : I) : SimpleClass (Center D) :=
  @SimpleClass.of _ _ _ _ (signedPair_simple nd i)

def signedLabelIso (i : I) : (signedLabel nd i).rep ≅ signedPair C i :=
  let := signedPair_simple nd i
  SimpleClass.repOfIso _

theorem signedLabel_injective : Function.Injective (signedLabel nd) := by
  intro i j eq
  by_contra ne
  let f := (signedLabelIso nd i).symm ≪≫ eqToIso (congrArg SimpleClass.rep eq) ≪≫ signedLabelIso nd j
  let := signedPair_simple nd i
  have nz : 0 < Module.finrank ℂ (signedPair C i ⟶ signedPair C j) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f.hom,fun h =>
      id_nonzero (signedPair C i) (by rw [← f.hom_inv_id,h,Limits.zero_comp])⟩
  simpa [ne] using nz.trans_le (signedPair_hom_le nd i j)

end CatLib.IntrinsicSphericalization
