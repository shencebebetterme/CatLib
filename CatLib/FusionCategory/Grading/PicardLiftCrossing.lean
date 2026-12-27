/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:15:18 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardTwistPassage
public import CatLib.FusionCategory.Grading.CrossedMarking
public import CatLib.FusionCategory.Grading.PicardCentralMarking

/-! # Extending the prescribed lift out of the homogeneous Picard model -/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CompatibleReassociation
open CategoryTheory MonoidalCategory BraidedAut
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {C D : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {P : PicardMultiplication k G C} {a : P.Reassociation} {b : P.NeutralCharge}
    {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal] (t : b.Twist L)
    (h : P.CompatibleReassociation a) (j : (P.homogeneousGrading a).Correction)
local notation "K" => corrected h j
local notation "S" => system h j
local notation "Z" => centerFunctor h j b
local notation "F₀" => (Z) ⋙ Center.forget (K)

theorem cover_neutral (n : K) (p : n.degree = 1) :
    ∃ Y, Nonempty ((F₀).obj Y ≅ n) := by
  let W : P.Homogeneous := 𝟙_ K
  have d : W.degree = 1 := (h.neutralTensor j).neutral _
  let := h.orbit j W.obj d (Iso.refl _)
  obtain ⟨Y,⟨e⟩⟩ := value_cover W.obj n (p.trans d.symm)
  let i := BimoduleFunctor.centerEvaluation (K)
  exact ⟨Y,⟨i.app ((h.actionFunctor j b).obj Y) ≪≫ e⟩⟩

variable [Category.{u} D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {γ : FusionGrading k D G} (B : CrossedBraiding γ) (hb : b.Positive)
    (I : h.corrected j ⥤ D) [I.Monoidal]
    (c : γ.SectorCover (fun m : h.corrected j => m.degree) I)
    (r : letI := h.centerBraided j b hb
         FusionGrading.SectorCover.Marking B (I := I) (h.centerFunctor j b))

/-- The homogeneous crossings and all their laws, before extending across I. -/
def sectorCrossings : c.Crossing B (F₀) L where
  iso m p X := supported t h j m p X
  natural p q f X := supported_natural t h j p q f X
  charge {g} {m} p {X Y} f := by
    subst g
    exact crossing_charge t h j m f
  tensor {g} {m} p X Y := by
    subst g
    exact crossing_tensor t h j hb m X Y
  product {g l} {m n} p q w X := by
    subst g l
    exact crossing_product t h j m n X
  right {g} {m n} p q w X := by
    subst g
    let := h.centerBraided j b hb
    obtain ⟨Y,⟨e⟩⟩ := h.cover_neutral j (b := b) n q
    exact ⟨_,r.neutral_rep X Y e (c.component q),supported_right t h j hb m n w Y e X⟩

end CatLib.PicardMultiplication.CompatibleReassociation
