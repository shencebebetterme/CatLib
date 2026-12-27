/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardCentralProducts
public import CatLib.FusionCategory.Grading.TaggedCentralTranslations

/-! # Evaluation of central translations

The neutral piece is the regular bimodule but its new tensor unit need
not literally equal the old one. Evaluating the relative product at the
old unit gives an equivalence carrying the new unit to the old. Thus
evaluation of translations at the new unit is again an equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type (u+1)} [Category.{u} C]
    [FusionCategory k C]

/-- A left unit for any regular multiplication represents the regular orbit. -/
theorem regular_orbit (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C C)
    (e : M = FiniteSemisimpleBimoduleCategory.regular k C)
    (V : BimoduleTensorProduct.{u,u+1} k C C C M.carrier M.carrier M.carrier)
    (w : M.carrier) (l : ∀ y, Nonempty (V.tensor.obj.toFunctor.obj (w,y) ≅ y)) :
    (actionRight C w).IsEquivalence := by
  subst M
  change BimoduleTensorProduct.{u,u+1} k C C C C C C at V
  change C at w
  let F := V.tensor.obj.atUnit
  let := V.outer.leftLinear (𝟙_ C)
  let : F.IsEquivalence := V.toRelativeDeligneTensorProduct.atUnit_isEquivalence
    (BimoduleTensorProduct.regular.{u,u+1} (k := k) (C := C)).tensor.property
  let e : tensorRight (F.obj w) ≅ actionRight C w ⋙ F := NatIso.ofComponents
    (fun X => V.outer.leftIso X w (𝟙_ C))
    (fun f => Functor.LaxLeftLinear.μₗ_naturality_left (V.tensor.obj.first (𝟙_ C)) f w)
  let i : F.obj w ≅ 𝟙_ C := (l _).some
  let u : actionRight C w ⋙ F ≅ 𝟭 C := e.symm ≪≫
    NatIso.ofComponents (fun X => whiskerLeftIso X i ≪≫ ρ_ X) (by
      intro X Y f
      change f ▷ F.obj w ≫ Y ◁ i.hom ≫ (ρ_ Y).hom = (X ◁ i.hom ≫ (ρ_ X).hom) ≫ f
      rw [← whisker_exchange_assoc,rightUnitor_naturality,Category.assoc])
  let : (actionRight C w ⋙ F).IsEquivalence := Functor.isEquivalence_of_iso u.symm
  exact Functor.isEquivalence_of_comp_right (actionRight C w) F

namespace CompatibleReassociation
variable [IsAlgClosed k] {P : PicardMultiplication k G C} {a : P.Reassociation}
    (h : P.CompatibleReassociation a) (j : (P.homogeneousGrading a).Correction)
    (b : P.NeutralCharge)
local notation "K" => corrected h j

/-- The orbit of an arbitrary representative of the tensor unit. -/
theorem orbit {g : G} (w : (P.piece g).carrier) (d : g = 1)
    (u : (P.tag g).obj w ≅ 𝟙_ K) : (actionRight C w).IsEquivalence := by
  subst g
  let q : (1 : G)*1 = 1 := one_mul _
  apply regular_orbit (P.piece 1) P.one (P.productTo q) w
  intro y
  let z : K := (P.tag 1).obj y
  let u' : (show K from (P.tag 1).obj w) ≅ 𝟙_ K := u
  let e : (P.tag 1).obj ((P.multiplyTo q).obj (w,y)) ≅ (P.tag 1).obj y :=
    ((P.tagProductIso q).app (w,y)).symm ≪≫ whiskerRightIso u' z ≪≫ λ_ z
  exact ⟨(P.tag 1).preimageIso e⟩

omit [IsAlgClosed k] in
theorem value_full {g : G} (w : (P.piece g).carrier) [(actionRight C w).IsEquivalence]
    (X Y : C)
    (f : (P.translateLeft X).obj ((P.tag g).obj w) ⟶ (P.translateLeft Y).obj ((P.tag g).obj w)) :
    ∃ a : X ⟶ Y, (P.translateMap a).app ((P.tag g).obj w) = f :=
  (actionRight C w ⋙ P.tag g).map_surjective f

omit [IsAlgClosed k] in
theorem value_cover {g : G} (w : (P.piece g).carrier) [(actionRight C w).IsEquivalence]
    (Y : P.Homogeneous) (e : Y.degree = g) :
    ∃ X : C, Nonempty ((P.translateLeft X).obj ((P.tag g).obj w) ≅ Y) := by
  obtain ⟨i,y⟩ := Y
  change i = g at e
  subst i
  let F := actionRight C w
  exact ⟨F.objPreimage y,⟨(P.tag g).mapIso (F.objObjPreimageIso y)⟩⟩

variable [Finite G]

include b in
/-- Every neutral charge determines a central inclusion after completing
the corrected homogeneous category under finite sums. -/
theorem neutralCrossing : Nonempty (h.system j).grading.NeutralCrossing := by
  let W : P.Homogeneous := 𝟙_ K
  have d : W.degree = 1 := (h.neutralTensor j).neutral _
  let := h.orbit j W.obj d (Iso.refl _)
  apply (h.system j).canonical.neutralCrossing (fun X => h.centralTranslation j b X)
  · intro X Y f
    obtain ⟨r,e⟩ := value_full W.obj X Y f
    exact ⟨h.centralMap j b r,e⟩
  · exact fun X Y => ⟨X ⊗ Y,⟨(h.centralProduct j b X Y).symm⟩⟩
  · intro Y e
    exact value_cover W.obj Y (e.trans d.symm)

end CompatibleReassociation
end CatLib.PicardMultiplication
