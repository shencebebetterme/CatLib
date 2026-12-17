/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCocycle
public import CatLib.Models.GradedVec.PureTensor

/-! # Coherence for the cocycle-twisted graded tensor product

On four homogeneous vectors the pentagon is the three-cocycle equation.
The triangle uses the same equation with both middle degrees equal to the identity.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CatLib

namespace GradedVec

universe u
variable {k G : Type u} [CommRing k] [Group G]
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

/-- A map on a left-associated triple tensor product is determined by its values on
homogeneous pure tensors. -/
theorem leftTriple_ext (X Y Z V : Discrete G ⥤ ModuleCat.{u} k)
    (f f' : (X ⊗ Y) ⊗ Z ⟶ V)
    (agree : ∀ a b c (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) (z : Z.obj ⟨c⟩),
      let t := pureTensor (X ⊗ Y) Z rfl (pureTensor X Y rfl x y) z
      f.app ⟨a * b * c⟩ t = f'.app ⟨a * b * c⟩ t) : f = f' := by
  apply NatTrans.ext
  funext ⟨s⟩
  apply ModuleCat.hom_ext
  ext v
  induction v using convolution_induction (X ⊗ Y) Z s with
  | zero => simp
  | add x y hx hy => simp_all
  | pure ab c hs u z =>
    subst s
    induction u using convolution_induction X Y ab with
    | zero => simp
    | add x y hx hy => simp_all
    | pure a b hab x y =>
      subst ab
      exact agree a b c x y z

/-- A map on a left-associated fourfold tensor product is determined on four
homogeneous vectors. This is the generating family for the pentagon. -/
theorem leftFour_ext (W X Y Z V : Discrete G ⥤ ModuleCat.{u} k)
    (f f' : ((W ⊗ X) ⊗ Y) ⊗ Z ⟶ V)
    (agree : ∀ a b c d (w : W.obj ⟨a⟩) (x : X.obj ⟨b⟩) (y : Y.obj ⟨c⟩) (z : Z.obj ⟨d⟩),
      let t := pureTensor ((W ⊗ X) ⊗ Y) Z rfl
        (pureTensor (W ⊗ X) Y rfl (pureTensor W X rfl w x) y) z
      f.app ⟨a * b * c * d⟩ t = f'.app ⟨a * b * c * d⟩ t) : f = f' := by
  apply leftTriple_ext (W ⊗ X) Y Z
  intro ab c d u y z
  dsimp only
  induction u using convolution_induction W X ab with
  | zero => simp
  | add x y hx hy => simp_all
  | pure a b hab w x =>
    subst ab
    exact agree a b c d w x y z

variable (ω : G → G → G → kˣ)
variable (α : ∀ X Y Z : Discrete G ⥤ ModuleCat.{u} k, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))

/-- The associator rebrackets three homogeneous vectors and multiplies by their
associator scalar. The two degree witnesses permit reassociation inside a larger tensor. -/
def IsHomogeneousAssociator : Prop :=
  ∀ (X Y Z : Discrete G ⥤ ModuleCat.{u} k) (a b c ab s : G) (hab : a * b = ab)
    (hs : ab * c = s) (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) (z : Z.obj ⟨c⟩),
    (α X Y Z).app ⟨s⟩ (pureTensor (X ⊗ Y) Z hs (pureTensor X Y hab x y) z) =
      (ω a b c : k) • pureTensor X (Y ⊗ Z) (by rw [← mul_assoc, hab, hs])
        x (pureTensor Y Z rfl y z)

/-- The scalars on the two paths of the pentagon agree by the three-cocycle equation. -/
theorem pentagon_of_homogeneous_associator (hω : IsAssociatorCocycle ω)
    (hα : IsHomogeneousAssociator ω α) (W X Y Z : Discrete G ⥤ ModuleCat.{u} k) :
    α W X Y ▷ Z ≫ α W (X ⊗ Y) Z ≫ W ◁ α X Y Z = α (W ⊗ X) Y Z ≫ α W X (Y ⊗ Z) := by
  apply leftFour_ext
  intro a b c d w x y z
  dsimp only
  dsimp [IsHomogeneousAssociator] at hα
  simp only [NatTrans.comp_app, ModuleCat.comp_apply, whiskerRight_pureTensor,
    whiskerLeft_pureTensor, hα, pureTensor_smul_left, pureTensor_smul_right, map_smul,
    smul_smul]
  congr 1
  · exact congrArg Units.val (by simpa only [mul_assoc] using (hω a b c d).symm)
  · let t := pureTensor ((W ⊗ X) ⊗ Y) Z rfl
      (pureTensor (W ⊗ X) Y rfl (pureTensor W X rfl w x) y) z
    have pentagon := congrArg (fun f ↦ f.app ⟨a * b * c * d⟩ t)
      (MonoidalCategory.pentagon W X Y Z)
    simpa only [t, NatTrans.comp_app, ModuleCat.comp_apply, whiskerRight_pureTensor,
      whiskerLeft_pureTensor, associator_hom_pureTensor] using pentagon

/-- The twisted unitors obey the triangle. Only degree one of the middle object
contributes, where the cocycle identity equates the two scalar multipliers. -/
theorem triangle_of_homogeneous_associator (hω : IsAssociatorCocycle ω)
    (hα : IsHomogeneousAssociator ω α)
    (l : ∀ X : Discrete G ⥤ ModuleCat.{u} k, 𝟙_ _ ⊗ X ⟶ X)
    (r : ∀ X : Discrete G ⥤ ModuleCat.{u} k, X ⊗ 𝟙_ _ ⟶ X)
    (hl : ∀ (X) (g : G) (v : (𝟙_ _ ⊗ X).obj ⟨g⟩),
      (l X).app ⟨g⟩ v = (↑((ω 1 1 g)⁻¹) : k) • (λ_ X).hom.app ⟨g⟩ v)
    (hr : ∀ (X) (g : G) (v : (X ⊗ 𝟙_ _).obj ⟨g⟩),
      (r X).app ⟨g⟩ v = (ω g 1 1 : k) • (ρ_ X).hom.app ⟨g⟩ v)
    (X Y : Discrete G ⥤ ModuleCat.{u} k) :
    α X (𝟙_ _) Y ≫ X ◁ l Y = r X ▷ Y := by
  apply leftTriple_ext
  intro a b c x u y
  dsimp only
  by_cases hb : b = 1
  · subst b
    dsimp [IsHomogeneousAssociator] at hα
    simp only [NatTrans.comp_app, ModuleCat.comp_apply, hα, map_smul, whiskerLeft_pureTensor,
      whiskerRight_pureTensor, hl, hr, pureTensor_smul_left, pureTensor_smul_right, smul_smul]
    congr 1
    · simpa using congrArg Units.val (hω.unit_scalars a c)
    · let t := pureTensor (X ⊗ 𝟙_ _) Y rfl (pureTensor X (𝟙_ _) rfl x u) y
      have triangle := congrArg (fun f ↦ f.app ⟨a * 1 * c⟩ t) (MonoidalCategory.triangle X Y)
      simpa only [t, NatTrans.comp_app, ModuleCat.comp_apply, whiskerRight_pureTensor,
        whiskerLeft_pureTensor, associator_hom_pureTensor] using triangle
  · have : Subsingleton ((𝟙_ (Discrete G ⥤ ModuleCat.{u} k)).obj ⟨b⟩) :=
      ModuleCat.isZero_iff_subsingleton.mp (convolutionUnit_isZero k G b hb)
    simp [Subsingleton.elim u 0]

end GradedVec

end CatLib
