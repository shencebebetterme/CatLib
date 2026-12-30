/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:21:36 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeTransportRibbon
public import CatLib.TensorCategory.Crossed.Ribbon

/-!
# Canonicity of the homogeneous translations

The split unit tests can vary independently in every degree. A
comparison over the identity is unique, commutes with all the crossed
braidings and is compatible with the tensorators and the group law.
-/

@[expose] public section
noncomputable section
namespace CatLib.SemisimpleGrading
open CategoryTheory MonoidalCategory
attribute [local instance] neutralMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type*} [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [TensorCategory k C] [SemisimpleMultitensorCategory k C] {γ : SemisimpleGrading k C G}
local notation "R" => RelativeCenter (ObjectProperty.ι (component k γ 1))

namespace Crossing
variable (a b : ∀ g, Anchor k γ g)

/-- The distinguished change of tests. -/
def comparison (g : G) : family a g ≅ family b g :=
  NatIso.ofComponents (fun X => liftIso (a g) (chosen a g X) (chosen b g X) (Iso.refl X))
    fun {X Y} f => by
      have l := (isOver_map a g f).comp (isOver_lift (a g) (chosen a g Y) (chosen b g Y) (𝟙 Y))
      have r := (isOver_lift (a g) (chosen a g X) (chosen b g X) (𝟙 X)).comp (isOver_map b g f)
      simp only [Category.id_comp, Category.comp_id] at l r
      exact l.unique (a g) r

theorem isOver_comparison (g : G) (X : R) :
    (chosen a g X).IsOver (chosen b g X) (𝟙 X) ((comparison a b g).hom.app X) :=
  isOver_lift (a g) _ _ _

theorem comparison_unique (g : G) (e : family a g ≅ family b g)
    (he : ∀ X, (chosen a g X).IsOver (chosen b g X) (𝟙 X) (e.hom.app X)) :
    e = comparison a b g := by
  exact Iso.ext (NatTrans.ext (funext fun X =>
    (he X).unique (a g) (isOver_comparison a b g X)))

theorem comparison_trans (c : ∀ g, Anchor k γ g) (g : G) :
    comparison a b g ≪≫ comparison b c g = comparison a c g := by
  apply comparison_unique
  intro X
  have h := (isOver_comparison a b g X).comp (isOver_comparison b c g X)
  rw [Category.id_comp] at h
  exact h

theorem comparison_monoidal (g : G) :
    letI := monoidal a g
    letI := monoidal b g
    (comparison a b g).hom.IsMonoidal := by
  let := monoidal a g
  let := monoidal b g
  constructor
  · have h := (isOver_εIso a g).comp (isOver_comparison a b g _)
    rw [Category.id_comp] at h
    exact h.unique (a g) (isOver_εIso b g)
  · intro X Y
    have l := (isOver_μIso a g X Y).comp (isOver_comparison a b g _)
    have r := ((isOver_comparison a b g X).tensor (isOver_comparison a b g Y)).comp
      (isOver_μIso b g X Y)
    rw [Category.id_comp] at l
    rw [id_tensorHom_id, Category.id_comp] at r
    exact l.unique (a g) r

theorem comparison_one (X : R) :
    (comparison a b 1).hom.app X ≫ (oneIso b).hom.app X = (oneIso a).hom.app X := by
  have h := (isOver_comparison a b 1 X).comp (isOver_oneIso b X)
  rw [Category.id_comp] at h
  exact h.unique (a 1) (isOver_oneIso a X)

theorem comparison_mul (g h : G) (X : R) :
    (compIso a g h).hom.app X ≫ (comparison a b (g*h)).hom.app X =
      ((comparison a b g).hom.app ((family a h).obj X) ≫
        (family b g).map ((comparison a b h).hom.app X)) ≫ (compIso b g h).hom.app X := by
  have l := (isOver_compObjIso a g h X).comp (isOver_comparison a b (g*h) X)
  have k' := (isOver_comparison a b g ((family a h).obj X)).comp
    (isOver_map b g ((comparison a b h).hom.app X))
  rw [Category.id_comp] at k'
  have m : (comp (chosen a h X) (chosen a g _) (a g)).IsOver
      (comp (chosen b h X) (chosen b g _) (b g)) (𝟙 X)
      ((comparison a b g).hom.app ((family a h).obj X) ≫
        (family b g).map ((comparison a b h).hom.app X)) := by
    apply isOver_of_tensor (a g)
    intro U V u v w
    rw [comp_e_tensor _ _ (a g) U V u v w, comp_e_tensor _ _ (b g) U V u v w]
    exact pairE_comp_hom (isOver_comparison a b h X) k' U V u v
  exact l.unique (a (g*h)) (m.comp (isOver_compObjIso b g h X))

theorem comparison_cross {g : G} (X : R) (hx : component k γ g X.1) (Y : R) :
    (cross a hx Y).hom ≫ (comparison a b g).hom.app Y ▷ X = (cross b hx Y).hom :=
  RelativeCenter.Hom.ext
    ((isOver_comparison a b g Y X.1 hx).trans (whiskerLeft_id_f_comp _ _ _))

/-- The inverse comparison used to state ribbon duality is the
cancellation isomorphism of the underlying CatLib action. -/
theorem invComp_eq (g : G) (X : R) :
    letI := action a
    invComp a g X = (CategoricalGroupAction.cancelIsoOfMul R (inv_mul_cancel g)).hom.app X := by
  let := action a
  unfold CategoricalGroupAction.cancelIsoOfMul
  rw [action_one a]
  simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  rfl

end Crossing
end CatLib.SemisimpleGrading
