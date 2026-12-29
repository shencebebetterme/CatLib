/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:39:03 +08:00
-/
module

public import CatLib.TensorCategory.Center.PositiveForget
public import CatLib.TensorCategory.Center.TransportSquare

/-! # Recognizing the positive symmetry through the dual action -/

@[expose] public section
noncomputable section
namespace CatLib.SectionTransport
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
open MonoidalOpposite Limits MonoidallyIsomorphic DualModuleCategory PositiveAction
universe u v
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C] (M : PicardModule k C)
local notation "N" => reverseBraided (A := C)
local notation "P" => Center.ofBraided C
local notation "O" => CenterOpposite.functor C
local notation "U" => Center.forget Cᴹᵒᵖ
local notation "R" => M.morita.dual.equiv.functor
local notation "I" => positiveInduction k C M.carrier
local notation "J" => centerAction C M.carrier k
local notation "DC" => DualModuleCategory C M.carrier k
local notation "V" => Center.forget (DC)
local notation "L" => (J) ⋙ V
local notation "B" => (O) ⋙ U ⋙ R
local notation "H" => M.morita.transport.equiv.functor

theorem right_factor :
    MonoidallyIsomorphic (rightForget C ⋙ I) (B) := by
  let E := mopEquiv C
  let : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
  let := E.inverseMonoidal
  exact (assoc (O) ((U) ⋙ E.inverse) (I)).trans <|
    (assoc (U) E.inverse (I)).whiskerLeft (O)

theorem positive_square :
    MonoidallyIsomorphic (L) (((H) ⋙ rightForget C) ⋙ I) := by
  have u : MonoidallyIsomorphic (𝟭 (Center C) ⋙ L) (L) :=
    ⟨(L).leftUnitor,inferInstanceAs (NatTrans.IsMonoidal (L).leftUnitor.hom)⟩
  exact u.symm.trans <| (square M).trans <|
    ((right_factor M).symm.whiskerLeft _).trans (assoc _ _ _).symm

include M in
theorem cancel_right (F G : Center C ⥤ Center C) [F.Braided] [G.Braided] [F.IsEquivalence]
    (h : MonoidallyIsomorphic (F ⋙ rightForget C) (G ⋙ rightForget C)) :
    MonoidallyIsomorphic F G := by
  apply reflect M
  exact ((right_factor M).symm.whiskerLeft F).trans <| (assoc _ _ _).symm.trans <|
    (h.whiskerRight _).trans <| (assoc _ _ _).trans ((right_factor M).whiskerLeft G)

end CatLib.SectionTransport
