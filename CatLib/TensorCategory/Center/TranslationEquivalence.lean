/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:19:44 +08:00
-/
module

public import CatLib.TensorCategory.Center.TranslationRecovery

/-! # The braided equivalence specified by the two central translations -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaDualEquivalence
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C D M : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [Category* M] [Abelian M]
    [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (t : MoritaDualEquivalence (C := C) (D := D) k M)
    {F : Center C ⥤ Center Dᴹᵒᵖ} [F.Monoidal]
attribute [local instance] actionLeft_preservesFiniteColimits
local notation "J" => DualModuleCategory.centerAction C M k
local notation "R" => t.equiv.functor
local notation "K" => FusionCenter.mapEquivalence (R)
local notation "B" => DualModuleCategory C M k

open MonoidallyIsomorphic
local notation "O" => CenterOpposite.functor D

/-- Reversal can be placed on the target of the center comparison. -/
@[instance_reducible] def oppositeBraided (D : Type*) [Category* D] [MonoidalCategory D] :
    letI := reverseBraiding (Center Dᴹᵒᵖ)
    (CenterOpposite.functor D).Braided := by
  let Q := CenterOpposite.functor D
  have h (X Y : Center D) : μ Q X Y ≫ Q.map (β_ Y X).inv =
      (β_ (Q.obj X) (Q.obj Y)).hom ≫ μ Q Y X := by
    let := reverseBraiding (Center D)
    let : Q.Braided := CenterOpposite.braided
    exact Functor.LaxBraided.braided (F := Q) X Y
  letI := reverseBraiding (Center Dᴹᵒᵖ)
  refine { (inferInstance : Q.Monoidal) with braided := fun X Y => ?_ }
  apply (cancel_mono (Q.map (β_ X Y).inv)).mp
  erw [Category.assoc,← Q.map_comp,Iso.hom_inv_id,Q.map_id,Category.comp_id,
    Category.assoc,h Y X]
  exact (Iso.inv_hom_id_assoc _ _).symm

/-- Central action followed by inverse right translations. -/
def selected : LinearBraidedEquivalence k (Center C) (Center D) := by
  let A := DualModuleCategory.centerEquivalenceOfFaithful k t.faithful
  let P := (FusionCenter.linearMapEquivalence (k := k) (R)).reverse
  letI := reverseBraiding (Center (B))
  letI := reverseBraiding (Center Dᴹᵒᵖ)
  letI : (O).Braided := oppositeBraided D
  letI : (O).Additive := { map_add := by intros; rfl }
  letI : (O).Linear k := { map_smul := by intros; rfl }
  let L : LinearBraidedEquivalence k (Center D) (Center Dᴹᵒᵖ) :=
    { equiv := (O).asEquivalence
      braided := inferInstanceAs (O).Braided
      additive := inferInstanceAs (O).Additive
      linear := inferInstanceAs ((O).Linear k) }
  exact A.trans (L.trans P).symm

theorem selected_comparison :
    MonoidallyIsomorphic (J) ((t.selected.equiv.functor ⋙ O) ⋙ K) := by
  let E := (O).asEquivalence.trans (K).asEquivalence
  let : E.functor.Monoidal := (inferInstance : ((O) ⋙ K).Monoidal)
  let := E.inverseMonoidal
  have u : MonoidallyIsomorphic (J) (((J) ⋙ E.inverse) ⋙ E.functor) :=
    (MonoidallyIsomorphic.rightUnitor (J)).symm.trans (((counit E).symm.whiskerLeft _).trans (assoc _ _ _).symm)
  exact u.trans (assoc ((J) ⋙ E.inverse) (O) (K)).symm

theorem selected_translation :
    letI := t.rightAction
    letI := t.bimoduleCategory
    Nonempty (CentralTranslationComparison M (t.selected.equiv.functor ⋙ O)) :=
  t.translation_of_comparison t.selected_comparison

theorem selected_iff (E : LinearBraidedEquivalence k (Center C) (Center D)) :
    t.selected.Isomorphic E ↔
      (letI := t.rightAction
       letI := t.bimoduleCategory
       Nonempty (CentralTranslationComparison M (E.equiv.functor ⋙ O))) := by
  constructor
  · intro i
    have w : MonoidallyIsomorphic t.selected.equiv.functor E.equiv.functor := i
    exact t.translation_of_comparison (t.selected_comparison.trans
      ((w.whiskerRight _).whiskerRight _))
  · rintro ⟨h⟩
    exact MonoidallyIsomorphic.cancel (O) <| MonoidallyIsomorphic.cancel (K) <|
      t.selected_comparison.symm.trans (t.comparison_of_translation h)

end CatLib.MoritaDualEquivalence
