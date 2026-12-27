/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:37:21 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralComparison
public import CatLib.FusionCategory.Grading.BrauerPicardClassification

/-! # Comparison of marked homogeneous systems under a change of base -/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory Limits FiniteSemisimpleBimoduleCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] {A B : Type (u+1)} [Category.{u} A] [Category.{u} B]
    [FusionCategory k A] [FusionCategory k B]
    (e : A ⥤ B) [e.Monoidal] [e.IsEquivalence] [e.Linear k]
    (P : PicardMultiplication k G A) (Q : PicardMultiplication k G B)

namespace Rebase
variable {P Q e} (j : Rebase e P Q) (a : P.CoherentReassociation) (b : Q.CoherentReassociation)
local notation "Xn" => CompatibleReassociation.neutralTensor (P := P) (And.left a.property) a.identityCorrection
local notation "Yn" => CompatibleReassociation.neutralTensor (P := Q) (And.left b.property) b.identityCorrection
local notation "L" => OrthogonalSum.Products.Comparisons.reassociation (P.comparisons a.val)
local notation "R" => OrthogonalSum.Products.Comparisons.reassociation (Q.comparisons b.val)

def tagIso (g : G) : P.tag g ⋙ j.map.total ≅ j.map.F g ⋙ Q.tag g :=
  NatIso.ofComponents (fun X => Iso.refl _) (fun f => by
    change j.map.total.map ((P.tag g).map f) ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id,Category.id_comp]
    exact j.map.total_map f)

theorem preserves_neutral (reg : j.IsMarked) (w : j.map.Intertwines a.val b.val) :
    ∃ i : (Xn).base ⋙ j.map.total ≅ e ⋙ (Yn).base, ∀ X Y : A,
      (j.map.tensorator ((Xn).base.obj X) ((Xn).base.obj Y)).inv ≫
          j.map.total.map ((Xn).μ X Y).hom ≫ i.hom.app (X ⊗ Y) =
        (R).map (i.hom.app X) (i.hom.app Y) ≫ ((Yn).μ (e.obj X) (e.obj Y)).hom ≫
          (Yn).base.map (Functor.LaxMonoidal.μ e X Y) := by
  let p : (1 : G) * 1 = 1 := one_mul 1
  unfold CompatibleReassociation.neutralTensor
  refine neutral_square (e := e) (J := j.J 1) (d := P.homogeneousGrading a.val)
    (d' := Q.homogeneousGrading b.val) P.one Q.one (P.productTo p) (Q.productTo p) (j.changeTo p)
    _ _ a.identityCorrection b.identityCorrection (P.tag 1) (Q.tag 1) _ _ _ _ _ _
    j.map.total (fun X Y => (j.map.tensorator X Y).symm) reg rfl rfl ?_ (j.tagIso 1) ?_
  · intro X Y Z
    rw [j.changeTo_app,j.changeTo_app,j.changeTo_app,j.changeTo_app]
    exact j.map.intertwines_reindex a.property.1 b.property.1 w p p p p X Y Z
  · intro X Y
    change (j.map.tensorator ((P.tag 1).obj X) ((P.tag 1).obj Y)).inv ≫
      j.map.total.map ((P.tagProductIso p).hom.app (X,Y)) ≫ 𝟙 _ ≫
        (Q.tag 1).map (j.changeTo p |>.app X Y).hom =
      (R).map (𝟙 _) (𝟙 _) ≫ (Q.tagProductIso p).hom.app ((j.map.F 1).obj X,(j.map.F 1).obj Y)
    rw [Category.id_comp, (R).map_id, Category.id_comp, j.changeTo_app, Iso.inv_comp_eq]
    exact (j.map.tensorator_relabel p X Y).symm

end Rebase
end CatLib.PicardMultiplication
