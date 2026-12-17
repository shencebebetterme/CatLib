/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.GradedVec.PureTensor

/-! # The associator and unit constraints of cocycle-twisted graded modules

A scalar depending on three degrees acts diagonally on the corresponding summands.
An invertible scalar in each degree gives the inverse map by reciprocal scaling.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace CatLib.GradedVec

universe u
variable {k G : Type u} [CommRing k] [Group G]
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

/-- Define a map from a convolution component by specifying a map on every summand. -/
abbrev convolutionDesc (X Y : Discrete G ⥤ ModuleCat.{u} k) {g : G} {V : ModuleCat k}
    (f : ∀ a b (_ : a * b = g), X.obj ⟨a⟩ ⊗ Y.obj ⟨b⟩ ⟶ V) :
    (X ⊗ Y).obj ⟨g⟩ ⟶ V :=
  GradedObject.Monoidal.tensorObjDesc (X₁ := family k G X) (X₂ := family k G Y) f

/-- The map descended from f evaluates on x ⊗ y by applying f on the corresponding summand. -/
theorem desc_pure (X Y : Discrete G ⥤ ModuleCat.{u} k) {a b g : G} {V : ModuleCat k}
    (f : ∀ a b (_ : a * b = g), X.obj ⟨a⟩ ⊗ Y.obj ⟨b⟩ ⟶ V)
    (h : a * b = g) (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) :
    convolutionDesc X Y f (pureTensor X Y h x y) = f a b h (x ⊗ₜ[k] y) :=
  congr($(GradedObject.Monoidal.ι_tensorObjDesc (X₁ := family k G X) (X₂ := family k G Y)
    f a b h) (x ⊗ₜ[k] y))

/-- Act by `r a b` on the summand of degrees `a,b` in a tensor product. -/
def pairScale (r : G → G → k) (X Y : Discrete G ⥤ ModuleCat.{u} k) : X ⊗ Y ⟶ X ⊗ Y :=
  Discrete.natTrans fun ⟨g⟩ ↦ convolutionDesc X Y fun a b h ↦ r a b • convolutionι X Y a b g h

@[simp] theorem pairScale_pureTensor (r : G → G → k) (X Y : Discrete G ⥤ ModuleCat.{u} k)
    {a b g : G} (h : a * b = g) (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) :
    (pairScale r X Y).app ⟨g⟩ (pureTensor X Y h x y) = r a b • pureTensor X Y h x y :=
  desc_pure X Y _ h x y

/-- Act by `r a b c` on the triple summand of homogeneous degrees `a,b,c`. -/
def tripleScale (r : G → G → G → k) (X Y Z : Discrete G ⥤ ModuleCat.{u} k) :
    X ⊗ Y ⊗ Z ⟶ X ⊗ Y ⊗ Z :=
  Discrete.natTrans fun ⟨g⟩ ↦ convolutionDesc X (Y ⊗ Z) fun a bc h ↦
    (X.obj ⟨a⟩ ◁ (pairScale (r a) Y Z).app ⟨bc⟩) ≫ convolutionι X (Y ⊗ Z) a bc g h

@[simp] theorem tripleScale_pureTensor (r : G → G → G → k) (X Y Z : Discrete G ⥤ ModuleCat.{u} k)
    {a b c bc g : G} (hbc : b * c = bc) (hg : a * bc = g)
    (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) (z : Z.obj ⟨c⟩) :
    (tripleScale r X Y Z).app ⟨g⟩ (pureTensor X (Y ⊗ Z) hg x (pureTensor Y Z hbc y z)) =
      r a b c • pureTensor X (Y ⊗ Z) hg x (pureTensor Y Z hbc y z) := by
  change convolutionDesc X (Y ⊗ Z) _ _ = _
  rw [desc_pure]
  change pureTensor X (Y ⊗ Z) hg x ((pairScale (r a) Y Z).app _ (pureTensor Y Z hbc y z)) = _
  simp

private theorem rightTriple_ext (X Y Z V : Discrete G ⥤ ModuleCat.{u} k) (f f' : X ⊗ Y ⊗ Z ⟶ V)
    (h : ∀ a b c (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) (z : Z.obj ⟨c⟩),
      let t := pureTensor X (Y ⊗ Z) rfl x (pureTensor Y Z rfl y z)
      f.app ⟨a * (b * c)⟩ t = f'.app ⟨a * (b * c)⟩ t) : f = f' := by
  apply NatTrans.ext
  funext ⟨g⟩
  apply ModuleCat.hom_ext
  ext t
  induction t using convolution_induction X (Y ⊗ Z) g with
  | zero => simp
  | add _ _ hu hv => simp_all
  | pure a bc hg x yz =>
    subst g
    induction yz using convolution_induction Y Z bc with
    | zero => simp
    | add _ _ hu hv => simp_all
    | pure b c hbc y z =>
      subst bc
      exact h a b c x y z

/-- Diagonal scaling of a triple tensor is invertible if each scalar is a unit. -/
def tripleScaleIso (ω : G → G → G → kˣ) (X Y Z : Discrete G ⥤ ModuleCat.{u} k) :
    X ⊗ Y ⊗ Z ≅ X ⊗ Y ⊗ Z where
  hom := tripleScale (fun a b c ↦ ↑(ω a b c)) X Y Z
  inv := tripleScale (fun a b c ↦ ↑((ω a b c)⁻¹)) X Y Z
  hom_inv_id := by
    apply rightTriple_ext X Y Z
    intro a b c x y z
    dsimp only
    simp [smul_smul]
  inv_hom_id := by
    apply rightTriple_ext X Y Z
    intro a b c x y z
    dsimp only
    simp [smul_smul]

/-- EGNO's associator multiplies a homogeneous triple by `ω a b c` as it rebrackets it. -/
def twistAssociator (ω : G → G → G → kˣ) (X Y Z : Discrete G ⥤ ModuleCat.{u} k) :
    (X ⊗ Y) ⊗ Z ≅ X ⊗ Y ⊗ Z :=
  α_ X Y Z ≪≫ tripleScaleIso ω X Y Z

@[simp] theorem twistAssociator_hom_pureTensor (ω : G → G → G → kˣ)
    (X Y Z : Discrete G ⥤ ModuleCat.{u} k) {a b c ab g : G} (hab : a * b = ab)
    (hg : ab * c = g) (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) (z : Z.obj ⟨c⟩) :
    (twistAssociator ω X Y Z).hom.app ⟨g⟩ (pureTensor (X ⊗ Y) Z hg (pureTensor X Y hab x y) z) =
      (↑(ω a b c) : k) • pureTensor X (Y ⊗ Z) (by simpa [← hab, mul_assoc] using hg) x
        (pureTensor Y Z rfl y z) := by
  simp [twistAssociator, tripleScaleIso, associator_hom_pureTensor]

/-- Multiply each component of a graded space by the unit `s g`. -/
def gradeScaleIso (s : G → kˣ) (X : Discrete G ⥤ ModuleCat.{u} k) : X ≅ X :=
  Discrete.natIso fun ⟨g⟩ ↦
    { hom := (↑(s g) : k) • 𝟙 _
      inv := (↑((s g)⁻¹) : k) • 𝟙 _
      hom_inv_id := by simp [Linear.comp_smul, smul_smul]
      inv_hom_id := by simp [Linear.comp_smul, smul_smul] }

/-- The left unit constraint for an arbitrary, possibly unnormalized, cocycle. -/
def twistLeftUnitor (ω : G → G → G → kˣ) (X : Discrete G ⥤ ModuleCat.{u} k) :
    (𝟙_ _) ⊗ X ≅ X := λ_ X ≪≫ gradeScaleIso (fun g ↦ (ω 1 1 g)⁻¹) X

/-- The right unit constraint for an arbitrary, possibly unnormalized, cocycle. -/
def twistRightUnitor (ω : G → G → G → kˣ) (X : Discrete G ⥤ ModuleCat.{u} k) :
    X ⊗ (𝟙_ _) ≅ X := ρ_ X ≪≫ gradeScaleIso (fun g ↦ ω g 1 1) X

@[simp] theorem twistLeftUnitor_hom_app (ω : G → G → G → kˣ) (X : Discrete G ⥤ ModuleCat.{u} k)
    (g : G) : (twistLeftUnitor ω X).hom.app ⟨g⟩ = (↑((ω 1 1 g)⁻¹) : k) • (λ_ X).hom.app ⟨g⟩ := by
  change (λ_ X).hom.app ⟨g⟩ ≫ (_ • 𝟙 _) = _
  simp

@[simp] theorem twistRightUnitor_hom_app (ω : G → G → G → kˣ) (X : Discrete G ⥤ ModuleCat.{u} k)
    (g : G) : (twistRightUnitor ω X).hom.app ⟨g⟩ = (↑(ω g 1 1) : k) • (ρ_ X).hom.app ⟨g⟩ := by
  change (ρ_ X).hom.app ⟨g⟩ ≫ (_ • 𝟙 _) = _
  simp

end CatLib.GradedVec
