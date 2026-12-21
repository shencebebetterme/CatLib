/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:27:21 +08:00
-/
module

public import CatLib.GroupTheory.ScalarTwoCocycles
public import CatLib.FusionCategory.Pointed.TwistRigidity
public import CatLib.Models.GradedVec.Twist.Classification
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-! # Pullback and scalar tensorator on untwisted graded spaces -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec SubgroupDatum
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {𝕜 : Type} [Field 𝕜]
variable {G : Type} [Group G]
local notation "h₀" => trivialTwist 𝕜 G
local notation "V" => Untwisted 𝕜 G
local notation "Z" => Center (Untwisted 𝕜 G)
open Functor.LaxMonoidal ScalarCocycle
variable (p q : MulAut G) (j l : scalarCocycles G 𝕜ˣ)

/-- Pull back degrees by p and scale the tensorator on the resulting
pair of degrees by j. In particular a line of degree g moves to p⁻¹(g). -/
def scalarAuto (p : MulAut G) (_j : scalarCocycles G 𝕜ˣ) : V ⥤ V := (regrade p (h₀)).functor ⋙ (changeTwist (h₀) (h₀)).functor

instance scalarAutoEquivalence : (scalarAuto p j).IsEquivalence :=
  (regrade p (h₀)).isEquivalence_functor

instance scalarAutoAdditive : (scalarAuto p j).Additive :=
  Functor.additive_of_preserves_binary_products _

instance scalarAutoLinear : (scalarAuto p j).Linear 𝕜 :=
  inferInstanceAs ((regrade p (h₀)).functor.Linear 𝕜)

instance scalarAutoMonoidal : (scalarAuto p j).Monoidal := by
  letI := gaugeMonoidal (h₀) (h₀) (mem_iff.mp j.property)
  exact (inferInstance : ((regrade p (h₀)).functor ⋙ (changeTwist (h₀) (h₀)).functor).Monoidal)

theorem scalarAuto_tensor (X Y : V) {a b g : G} (e : a*b=g)
    (v : X.obj.obj ⟨p a⟩) (w : Y.obj.obj ⟨p b⟩) :
    (μ (scalarAuto p j) X Y).hom.app ⟨g⟩
      (pureTensor (reindexDiagram p.toEquiv X.obj) (reindexDiagram p.toEquiv Y.obj) e v w) =
      (j.val a b : 𝕜) • pureTensor X.obj Y.obj
        ((p.map_mul a b).symm.trans (congrArg p e)) v w := by
  let D := reindexDiagram p.toEquiv X.obj
  let H := reindexDiagram p.toEquiv Y.obj
  change (reindexTensorHom p X.obj Y.obj).app _ ((pairScale (fun a b => (j.val a b : 𝕜))
    D H).app _ (pureTensor D H e v w)) = _
  rw [pairScale_pureTensor,map_smul,reindexTensorHom_pure]

theorem scalarAuto_map {X Y : V} (f : X ⟶ Y) (a : G) (v : X.obj.obj ⟨p a⟩) :
    ((scalarAuto p j).map f).hom.app ⟨a⟩ v = f.hom.app ⟨p a⟩ v := rfl

theorem tensor_pure {X Y X' Y' : Untwisted 𝕜 G} (f : X ⟶ X') (g : Y ⟶ Y')
    {a b : G} (v : X.obj.obj ⟨a⟩) (w : Y.obj.obj ⟨b⟩) :
    (f ⊗ₘ g).hom.app ⟨a*b⟩ (pureTensor X.obj Y.obj rfl v w) =
      pureTensor X'.obj Y'.obj rfl (f.hom.app ⟨a⟩ v) (g.hom.app ⟨b⟩ w) :=
  tensorHom_pureTensor X.obj Y.obj rfl f.hom g.hom v w

set_option maxHeartbeats 300000 in
theorem scalarAuto_comp : MonoidallyIsomorphic (scalarAuto p j ⋙ scalarAuto q l)
    (scalarAuto (p*q) (l * pull q j)) := by
  let F := scalarAuto p j
  let H := scalarAuto q l
  let S := scalarAuto (p*q) (l * pull q j)
  let e : F ⋙ H ≅ S := NatIso.ofComponents (fun X => ObjectProperty.isoMk (IsFinite 𝕜 G)
    (Discrete.natIso fun ⟨a⟩ => Iso.refl (X.obj.obj ⟨p (q a)⟩))) (by
      intro X Y f
      apply ObjectProperty.hom_ext (IsFinite 𝕜 G)
      apply NatTrans.ext
      funext ⟨a⟩
      exact (Category.comp_id (f.hom.app ⟨p (q a)⟩)).trans (Category.id_comp _).symm)
  refine ⟨e,isMonoidal_of_tensor e.hom (fun X Y => ?_)⟩
  apply ObjectProperty.hom_ext (IsFinite 𝕜 G)
  apply homogeneousTensor_ext
  intro a b v w
  change ((H.map (μ F X Y)).hom.app ⟨a*b⟩
    ((μ H (F.obj X) (F.obj Y)).hom.app ⟨a*b⟩ (pureTensor _ _ rfl v w))) =
      (μ S X Y).hom.app ⟨a*b⟩ ((e.hom.app X ⊗ₘ e.hom.app Y).hom.app ⟨a*b⟩ (pureTensor _ _ rfl v w))
  erw [tensor_pure (e.hom.app X) (e.hom.app Y) v w,scalarAuto_tensor q l (F.obj X) (F.obj Y) rfl v w,map_smul,scalarAuto_map q l,
    scalarAuto_tensor p j X Y,scalarAuto_tensor (p*q) (l * pull q j) X Y,smul_smul]
  rw [show (l * pull q j).val a b = l.val a b * j.val (q a) (q b) from rfl, Units.val_mul]
  rfl

set_option maxHeartbeats 300000 in
theorem scalarAuto_congr (h : classes G 𝕜ˣ j = classes G 𝕜ˣ l) :
    MonoidallyIsomorphic (scalarAuto p j) (scalarAuto p l) := by
  obtain ⟨s,h⟩ := (classes_eq_iff j l).mp h
  let e : scalarAuto p j ≅ scalarAuto p l :=
    NatIso.ofComponents (fun X => ObjectProperty.isoMk (IsFinite 𝕜 G)
      (gradeScaleIso s (reindexDiagram p.toEquiv X.obj))) (by
        intro X Y f
        apply ObjectProperty.hom_ext (IsFinite 𝕜 G)
        apply NatTrans.ext
        funext ⟨a⟩
        apply ModuleCat.hom_ext
        ext v
        exact (map_smul (f.hom.app ⟨p a⟩).hom (s a : 𝕜) (show X.obj.obj ⟨p a⟩ from v)).symm)
  refine ⟨e,isMonoidal_of_tensor e.hom (fun X Y => ?_)⟩
  apply ObjectProperty.hom_ext (IsFinite 𝕜 G)
  apply homogeneousTensor_ext
  intro a b v w
  change (s (a*b) : 𝕜) • ((μ (scalarAuto p j) X Y).hom.app ⟨a*b⟩ (pureTensor _ _ rfl v w)) =
    (μ (scalarAuto p l) X Y).hom.app ⟨a*b⟩ ((e.hom.app X ⊗ₘ e.hom.app Y).hom.app ⟨a*b⟩
      (pureTensor _ _ rfl v w))
  erw [scalarAuto_tensor p j X Y rfl v w,tensor_pure (e.hom.app X) (e.hom.app Y) v w]
  change _ = (μ (scalarAuto p l) X Y).hom.app ⟨a*b⟩ (pureTensor (reindexDiagram p.toEquiv X.obj) (reindexDiagram p.toEquiv Y.obj) rfl
    ((s a : 𝕜) • v) ((s b : 𝕜) • w))
  erw [pureTensor_smul_left,pureTensor_smul_right,map_smul,map_smul,scalarAuto_tensor]
  simp only [smul_smul,← Units.val_mul]
  rw [mul_comm (s _),h,mul_comm (l.val a b),mul_assoc]

end CatLib.TwistedGradedVec
