/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:58:32 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductEquivalence
public import CatLib.TensorCategory.Extension.UnitFrame

/-!
# The marking at the translated unit

The neutral functor of a coherent Picard multiplication is determined by
the original left action on the tensor unit. The formula applies before
choosing any comparison between two systems.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory BalancedBifunctor TensorReassociation
open FiniteSemisimpleBimoduleCategory
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

section
variable {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k B B}
    (hm : M = regular k B)
    (T : BimoduleTensorProduct.{u,u+1} k B B B M.carrier M.carrier M.carrier)
    {a : T.tensor.obj.tripleLeft T.tensor.obj ≅ T.tensor.obj.tripleRight T.tensor.obj}
    (ha : IsReassociation T.outer T.outer T.outer T.outer a)
    {H : Type (u+1)} [Category.{u} H] [Preadditive H] [Linear k H]
    {A : TensorReassociation H} {D : A.GradedStructure k G}
    (z : D.Correction) (i : M.carrier ⥤ H) [i.Linear k] [i.Full] [i.Faithful] [i.Additive]
    (u : ∀ X, D.grade (i.obj X) = 1) (e : ∀ X, D.grade X = 1 → i.essImage X)
    (p : (reassociation a).Comparison A i)
    {L : B → H ⥤ H}
    {b : ∀ {X Y : B}, (X ⟶ Y) → ∀ x : H, (L X).obj x ⟶ (L Y).obj x}
    {c : ∀ (X Y : B) (x : H), (L X).obj ((L Y).obj x) ⟶ (L (X ⊗ Y)).obj x}
    {l : ∀ (X : B) (x y : H), (L X).obj (A.tensor x y) ⟶ A.tensor ((L X).obj x) y}
    (w : LeftChart (D.rescale z.val) L b c l T.outer i p.μ)
local notation "N" => neutralOfRegular M hm T a ha i u e p z

def regularFrame (hz : z.val 1 1 1 = 1) :
    UnitFrame (D.rescale z.val) L b c l (N).base (N).μ := by
  subst M
  let q := T.correctedComparison z a u p
  let d := scaleNatIso (z.val 1 1 1) a
  have hd : IsReassociation T.outer T.outer T.outer T.outer d := by
    have h : d = a := by
      apply Iso.ext
      exact NatTrans.ext (funext fun x => by
        change z.val 1 1 1 • a.hom.app x = _
        rw [hz,one_smul])
    rw [h]
    exact ha
  have t : T.tensor.obj.atUnit.IsEquivalence := T.toRelativeDeligneTensorProduct.atUnit_isEquivalence
    (BimoduleTensorProduct.regular.{u,u+1} (C := B) (k := k)).tensor.property
  have h : (reassociation d).PentagonAt (𝟙_ B) := fun X Y Z =>
    q.pentagon X Y Z (𝟙_ B) (z.property _ _ _ _)
  exact (@OuterActions.unitChart B _ _ T.tensor.obj T.outer d hd h t).frame _ q w

end

variable (P : PicardMultiplication k G B)

def leftActMap {X Y : B} (f : X ⟶ Y) (x : P.Homogeneous) :
    (P.translateLeft X).obj x ⟶ (P.translateLeft Y).obj x :=
  (P.tag x.degree).map (f ⊵ₗ x.obj)

def leftActComp (X Y : B) (x : P.Homogeneous) :
    (P.translateLeft X).obj ((P.translateLeft Y).obj x) ⟶ (P.translateLeft (X ⊗ Y)).obj x :=
  (P.tag x.degree).map (αₗ X Y x.obj).inv

namespace CoherentReassociation
variable {P} [IsAlgClosed k] (a : P.CoherentReassociation)
local notation "S" => CompatibleReassociation.neutralTensor (P := P) (And.left a.property) a.identityCorrection
local notation "A" => GradedStructure.rescale (P.homogeneousGrading a.val) a.identityCorrection.val

def frame : UnitFrame (A) P.translateLeft P.leftActMap P.leftActComp P.leftMove (S).base (S).μ := by
  let t : (1 : G) * 1 = 1 := one_mul 1
  unfold CompatibleReassociation.neutralTensor
  refine regularFrame (D := P.homogeneousGrading a.val) P.one (P.productTo t) _ a.identityCorrection
    (P.tag 1) _ _ _ ?_ rfl
  refine {
    lift := fun _ _ => Iso.refl _
    left := fun f x => ?_
    right := fun X _ _ f => ?_
    assoc := fun X Y x => ?_
    product := fun X x y => ?_ }
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
    rfl
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
    rfl
  · simp only [Iso.refl_hom,Category.comp_id,CategoryTheory.Functor.map_id,Category.id_comp]
    rfl
  · simp only [Iso.refl_hom,TensorReassociation.right,TensorReassociation.map_id,Category.id_comp]
    exact P.leftMove_relabel X t x y

end CoherentReassociation
end CatLib.PicardMultiplication
