/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:22:34 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Phase

/-! # The homogeneous objects of the zested category -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {f : C}


structure Piece (hf : IsFermion f) where
  odd : Bool
  obj : C
  degree : ScalarMonodromy (sign odd) f obj

variable {hf : IsFermion f}
namespace Piece
local notation "P" => Piece hf

instance : Category P := inferInstanceAs (Category (InducedCategory C (obj (hf := hf))))
instance : Preadditive P := inferInstanceAs (Preadditive (InducedCategory C (obj (hf := hf))))
instance : Linear ℂ P := inferInstanceAs (Linear ℂ (InducedCategory C (obj (hf := hf))))

def forget (hf : IsFermion f) : Piece hf ⥤ C := inducedFunctor obj
def ff (hf : IsFermion f) : (forget hf).FullyFaithful := fullyFaithfulInducedFunctor obj
instance : (forget hf).Additive where map_add := rfl
instance : (forget hf).Linear ℂ where map_smul _ _ := rfl

abbrev hom {X Y : P} (u : X ⟶ Y) : X.obj ⟶ Y.obj := u.hom
def lift {X Y : P} (g : X.obj ⟶ Y.obj) : X ⟶ Y := ⟨g⟩
theorem ext {X Y : P} {u v : X ⟶ Y} (e : hom u = hom v) : u = v :=
  (ff hf).map_injective e

def iso {X Y : P} (e : X.obj ≅ Y.obj) : X ≅ Y where
  hom := lift e.hom
  inv := lift e.inv
  hom_inv_id := ext e.hom_inv_id
  inv_hom_id := ext e.inv_hom_id

@[simp] theorem hom_comp {X Y Z : P} (g : X ⟶ Y) (k : Y ⟶ Z) :
    hom (g ≫ k) = hom g ≫ hom k := rfl
@[simp] theorem hom_id (X : P) : hom (𝟙 X) = 𝟙 _ := rfl
@[simp] theorem hom_zero (X Y : P) : hom (0 : X ⟶ Y) = 0 := rfl

theorem off {X Y : P} (n : X.odd ≠ Y.odd) (g : X ⟶ Y) : g = 0 := by
  let := hf.invertible.isEquivalence_tensorLeft
  apply ext
  rw [hom_zero]
  apply (tensorLeft f).map_injective
  rw [(tensorLeft f).map_zero]
  change f ◁ hom g = 0
  by_contra ne
  have e := doubleBraiding_naturality_right f (hom g)
  rw [X.degree,Y.degree,Linear.smul_comp,Linear.comp_smul,Category.comp_id,Category.id_comp] at e
  have m := smul_left_injective ℂ ne e
  revert m n
  cases X.odd <;> cases Y.odd <;> norm_num [sign]

def prod (X Y : P) : P where
  obj := tensor f X.odd Y.odd X.obj Y.obj
  odd := X.odd ^^ Y.odd
  degree := by
    have e : sign (X.odd ^^ Y.odd) = sign X.odd * sign Y.odd := by
      cases X.odd <;> cases Y.odd <;> simp [sign]
    rw [e]
    have a := X.degree.tensor_right Y.degree
    have m : ScalarMonodromy (1 : ℂˣ) f f := by
      apply ScalarMonodromy.one_iff.mpr
      change (β_ f f).hom ≫ (β_ f f).hom = _
      simp [hf.crossing]
    have b := m.tensor_right a
    rw [one_mul] at b
    cases hx : X.odd <;> cases hy : Y.odd <;> rw [hx,hy] at a b <;> first | exact a | exact b

def one (hf : IsFermion f) : Piece hf := ⟨false,𝟙_ C,ScalarMonodromy.unit_right f⟩

def map {X Y U V : P} (g : X ⟶ U) (k : Y ⟶ V) : prod X Y ⟶ prod U V :=
  if a : X.odd = U.odd then
    if b : Y.odd = V.odd then
      lift (pair f X.odd Y.odd (hom g) (hom k) ≫
        eqToHom (congrArg₂ (fun i j => tensor f i j U.obj V.obj) a b))
    else 0
  else 0

def unitRight (X : P) : (prod X (one hf)).obj ≅ X.obj := by
  change tensor f X.odd false X.obj (𝟙_ C) ≅ X.obj
  cases X.odd <;> exact ρ_ _

instance : MonoidalCategoryStruct P where
  tensorObj := prod
  tensorUnit := one hf
  tensorHom := map
  whiskerLeft X _ _ k := map (𝟙 X) k
  whiskerRight g Y := map g (𝟙 Y)
  leftUnitor X := iso (λ_ X.obj)
  rightUnitor X := iso (unitRight X)
  associator X Y Z := iso (assoc f (-printed) X.odd Y.odd Z.odd X.obj Y.obj Z.obj)

end Piece
end CatLib.Fermionic.Zest