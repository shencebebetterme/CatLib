/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:05:52 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Minimal
public import CatLib.CategoryTheory.Linear.TensorGenerators

/-! # Homogeneous generators with the original tensor product -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] {f : C} {hf : IsFermion f}

structure Plain (hf : IsFermion f) where
  odd : Bool
  obj : C
  degree : ScalarMonodromy (sign odd) f obj

namespace Plain
local notation "P" => Plain hf

instance : Category P := inferInstanceAs (Category (InducedCategory C (obj (hf := hf))))
instance : Preadditive P := inferInstanceAs (Preadditive (InducedCategory C (obj (hf := hf))))
instance : Linear ℂ P := inferInstanceAs (Linear ℂ (InducedCategory C (obj (hf := hf))))

abbrev forget (hf : IsFermion f) : Plain hf ⥤ C := inducedFunctor obj
def ff (hf : IsFermion f) : (forget hf).FullyFaithful := fullyFaithfulInducedFunctor obj
instance : (forget hf).Faithful := (ff hf).faithful
abbrev hom {X Y : P} (u : X ⟶ Y) : X.obj ⟶ Y.obj := u.hom
def lift {X Y : P} (g : X.obj ⟶ Y.obj) : X ⟶ Y := ⟨g⟩
theorem ext {X Y : P} {u v : X ⟶ Y} (e : hom u = hom v) : u = v := (ff hf).map_injective e
def iso {X Y : P} (e : X.obj ≅ Y.obj) : X ≅ Y := InducedCategory.isoMk e

def prod (X Y : P) : P where
  obj := X.obj ⊗ Y.obj
  odd := X.odd ^^ Y.odd
  degree := by
    have e : sign (X.odd ^^ Y.odd) = sign X.odd * sign Y.odd := by
      cases X.odd <;> cases Y.odd <;> simp [sign]
    rw [e]
    exact X.degree.tensor_right Y.degree

instance : MonoidalCategoryStruct P where
  tensorObj := prod
  whiskerLeft X _ _ f := InducedCategory.homMk (X.obj ◁ f.hom)
  whiskerRight f Y := InducedCategory.homMk (f.hom ▷ Y.obj)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨false,𝟙_ C,ScalarMonodromy.unit_right f⟩
  associator X Y Z := InducedCategory.isoMk (α_ X.obj Y.obj Z.obj)
  leftUnitor X := InducedCategory.isoMk (λ_ X.obj)
  rightUnitor X := InducedCategory.isoMk (ρ_ X.obj)

/-- The inclusion of tagged objects preserves tensor and unit by definition. -/
def homogeneousInducing : Monoidal.InducingFunctorData (forget hf) where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  whiskerLeft_eq X {_ _} f := by
    change X.obj ◁ f.hom = 𝟙 _ ≫ (X.obj ◁ f.hom) ≫ 𝟙 _
    simp
  whiskerRight_eq f Y := by
    change f.hom ▷ Y.obj = 𝟙 _ ≫ (f.hom ▷ Y.obj) ≫ 𝟙 _
    simp
  tensorHom_eq f g := by
    change (f.hom ⊗ₘ g.hom) = 𝟙 _ ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 _
    simp
  associator_eq X Y Z := by
    change (α_ X.obj Y.obj Z.obj).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 Z.obj)) ≫
      (α_ X.obj Y.obj Z.obj).hom ≫ (𝟙 X.obj ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp
  leftUnitor_eq X := by
    change (λ_ X.obj).hom = (𝟙 _ ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X.obj)) ≫ (λ_ X.obj).hom
    simp
  rightUnitor_eq X := by
    change (ρ_ X.obj).hom = (𝟙 _ ≫ (𝟙 X.obj ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ X.obj).hom
    simp

instance : MonoidalCategory P :=
  Monoidal.induced (forget hf) homogeneousInducing

instance : (forget hf).Monoidal :=
  Monoidal.fromInducedMonoidal (forget hf) homogeneousInducing

instance : (forget hf).Additive where map_add := rfl
instance : (forget hf).Linear ℂ where map_smul _ _ := rfl
instance : MonoidalPreadditive P := monoidalPreadditive_of_faithful (forget hf)
instance : MonoidalLinear ℂ P := MonoidalLinear.ofFaithful ℂ (forget hf)



instance : BraidedCategory P := BraidedCategory.ofFaithful (forget hf)
  (fun X Y => iso (β_ X.obj Y.obj)) (fun X Y => by
    change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
    simp)

instance : (forget hf).Braided where
  braided X Y := (Category.id_comp (β_ X.obj Y.obj).hom).trans (Category.comp_id _).symm

def tag (hf : IsFermion f) (j : SimpleClass C) : Plain hf :=
  ⟨(label hf j).odd,j.rep,(label hf j).degree⟩

def piece (X : P) : Piece hf := ⟨X.odd,X.obj,X.degree⟩

theorem off {X Y : P} (n : X.odd ≠ Y.odd) (g : X ⟶ Y) : g = 0 :=
  ext (congrArg Piece.hom (Piece.off (X := X.piece) (Y := Y.piece) n (Piece.lift (hom g))))

end Plain
end CatLib.Fermionic.Zest