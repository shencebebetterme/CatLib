/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:19:55 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.NormalForm
public import CatLib.Classification.RankFour.AdjointE8.Products
public import CatLib.FusionCategory.FusionChannels.FamilyRecognition

/-! # Tensor equivalence from a common trivalent frame -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open FusionTable FusionCenter
local notation "L" => Model.adjointE8.table_laws
open TensorCategory ChannelComparison FourWords
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 2400000

namespace Frame
variable {M : Coefficients} {P : Realization ℂ L} (X : Frame P M)

def normal : Labels (normalWords X.A (P.labels 3).rep) where
  index := P.labels
  iso
    | 0 => (fusionUnitClassRepIso ℂ).symm ≪≫ eqToIso
        (congrArg SimpleClass.rep (Model.adjointE8.table_laws.simple_labels ℂ P.labels P.table_eq).1.symm)
    | 1 => X.golden
    | 2 => X.mixed
    | 3 => Iso.refl _

universe u v

/-- Match the regular words linearly, then build tensor constraints from
the two intertwiners and descent through the six channel inclusions. -/
theorem equivalence {P : Realization.{u,0} ℂ L} {Q : Realization.{v,0} ℂ L}
    (X : Frame P M) (Y : Frame Q M) : IsTensorEquivalent ℂ P.C Q.C := by
  obtain ⟨E,l,⟨w⟩⟩ := (wordLabels X.normal).equivalence (k := ℂ) (wordLabels Y.normal)
  let a : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨p,q,H⟩ := X.split.diagram.global Y.split.diagram
    ((wordLabels X.normal).generators ℂ) (X := 𝟙_ P.C) (X' := 𝟙_ Q.C) (F := E.functor) rfl
    (w 0) (w 1) (w 2) (w 3) X.recouples Y.recouples
  have B := X.split.matched Y.split p q H
  let d := X.normal.generators ℂ
  obtain ⟨r⟩ := TensorLink.monoidal_of_generators (F := E.functor)
    (show 𝟙_ Q.C ≅ E.functor.obj (𝟙_ P.C) from w 0) d rfl _ (B.products d rfl)
  exact (isTensorEquivalent_iff ℂ P.C Q.C).mpr ⟨E,r,a,l⟩

end Frame

end CatLib.RankFour.AdjointE8
