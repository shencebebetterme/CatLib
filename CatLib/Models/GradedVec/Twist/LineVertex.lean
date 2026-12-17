/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:14:39 +08:00
-/
module

public import CatLib.Models.GradedVec.TensorLineVectors
public import CatLib.Models.GradedVec.Twist.LineAssociator
public import CatLib.Models.GradedVec.LineTensor

/-! # Canonical vertices for a pointed associator

In the basis sending the generator of a product line to the tensor
of the two generators, the recoupling coefficient is exactly the
given cocycle, with no additional factor from the choice of basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {G k : Type} [Group G] [Field k] {ω : G → G → G → kˣ}
    (hω : IsAssociatorCocycle ω)

abbrev basicLine (a : G) : TwistedGradedVec ω hω := line k a

local notation "L" => basicLine hω

def lineVertex (a b : G) {d : G} (p : a*b = d) : L d ⟶ L a ⊗ L b :=
  fromLine (X := line k a ⊗ line k b)
    (pureTensor (line k a).obj (line k b).obj p (lineVector a) (lineVector b))

theorem lineVertex_ne_zero (a b : G) {d : G} (p : a*b = d) : lineVertex hω a b p ≠ 0 := by
  subst d
  intro h
  let X := line k a ⊗ line k b
  have eq : pureTensor (line k a).obj (line k b).obj rfl
      (lineVector a) (lineVector b) = (0 : X.obj.obj ⟨a*b⟩) := by
    have e := congrArg (fromLineEquiv X (a*b)) h
    change (fromLine _).hom.app _ (lineVector _) = 0 at e
    rwa [fromLine_vector] at e
  have : Simple X := Simple.of_iso (lineTensorIso k a b)
  apply id_nonzero X
  apply tensorLine_hom_ext
  dsimp only
  rw [eq]
  simp

theorem lineVertex_isIso (a b : G) {d : G} (p : a*b = d) : IsIso (lineVertex hω a b p) := by
  have : Simple (L (a*b)) := simple_line k _
  have : Simple (L d) := simple_line k d
  have : Simple (L a ⊗ L b) := Simple.of_iso (show L a ⊗ L b ≅ L (a*b) from lineTensorIso k a b)
  exact isIso_of_hom_simple (lineVertex_ne_zero hω a b p)

theorem lineVertex_assoc (a b c : G) :
    lineVertex hω (a*b) c rfl ≫ lineVertex hω a b rfl ▷ L c ≫ (α_ (L a) (L b) (L c)).hom =
      (ω a b c : k) • (lineVertex hω a (b*c) (mul_assoc a b c).symm ≫ L a ◁ lineVertex hω b c rfl) := by
  let u := lineVertex hω a b rfl
  let v := lineVertex hω b c rfl
  let X := line k a ⊗ line k b ⊗ line k c
  apply (fromLineEquiv X (a*b*c)).injective
  change (twistAssociator ω (line k a).obj (line k b).obj (line k c).obj).hom.app _
      ((u.hom ▷ (line k c).obj).app _
        ((lineVertex hω (a*b) c rfl).hom.app _ (lineVector _))) =
    (ω a b c : k) • (((line k a).obj ◁ v.hom).app _
      ((lineVertex hω a (b*c) (mul_assoc a b c).symm).hom.app _ (lineVector _)))
  simp only [u, v, lineVertex, fromLine_vector, whiskerRight_pureTensor, whiskerLeft_pureTensor]
  exact twistAssociator_hom_pureTensor ω (line k a).obj (line k b).obj (line k c).obj
    rfl rfl (lineVector a) (lineVector b) (lineVector c)

end CatLib.TwistedGradedVec
