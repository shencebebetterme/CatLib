/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:36:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GradedClasses
public import CatLib.FusionCategory.Grading.RegularComponent
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # Crossed products in the Brauer–Picard description

Detection of crossed products before adjoining mixed sums, and the
fourth obstruction for these products. See Galindo, *Crossed product
tensor categories*, Proposition 3.6 and §6.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

/-- The object representing each degree acts essentially surjectively
on every other piece. This condition uses just the binary products. -/
def PicardMultiplication.IsCrossed (P : PicardMultiplication k G B) : Prop :=
  ∀ g, ∃ X : (P.piece g).carrier, ∀ h, ∀ Z : (P.piece (g*h)).carrier,
    ∃ Y : (P.piece h).carrier, Nonempty ((P.product g h).tensor.obj.toFunctor.obj (X,Y) ≅ Z)

namespace InvertibleBimoduleClass.Extension
variable {c : G → InvertibleBimoduleClass.{u+1,u} k B B}

theorem exists_crossed_iff :
    (∃ X : Extension c, X.products.IsCrossed) ↔
      ∃ P : PicardMultiplication k G B, P.classOf = c ∧ P.IsCrossed ∧
        ∃ w : P.HasReassociation, P.obstruction₄ w = 0 := by
  constructor
  · rintro ⟨X,h⟩
    exact ⟨X.products,X.represents,h,X.associator.property.1.hasReassociation,
      (PicardMultiplication.obstruction₄_eq_zero_iff_coherent _).mpr ⟨X.associator⟩⟩
  · rintro ⟨P,e,h,w,z⟩
    obtain ⟨a⟩ := (PicardMultiplication.obstruction₄_eq_zero_iff_coherent w).mp z
    exact ⟨⟨P,e,a⟩,h⟩

variable [IsAlgClosed k] [Finite G] (X : Extension c)
local notation "T" => X.system.Total
local notation "d" => X.system.grading
local notation "P" => X.products
local notation "J" g:max => CategoryTheory.Functor.comp (CategoryTheory.Equivalence.functor (X.component g)) (ObjectProperty.ι (FusionGrading.component k (T) (d) g))

/-- The essential-surjectivity condition on the prescribed products
detects strong grading of the realized tensor category in both directions. -/
theorem crossed_iff : (P).IsCrossed ↔ (d).IsStrong := by
  rw [FusionGrading.strong_iff]
  constructor
  · intro h g
    obtain ⟨U,hu⟩ := h g
    let e : (d).Component (g*g⁻¹) := ⟨𝟙_ (T), by
      rw [mul_inv_cancel]
      exact ((d).component k (T) 1).prop_unit⟩
    let Z := (X.component (g*g⁻¹)).inverse.obj e
    obtain ⟨V,⟨p⟩⟩ := hu g⁻¹ Z
    let t := (X.multiplicationIso g g⁻¹).app (U,V)
    let l := (J (g*g⁻¹)).mapIso p
    let r := ((d).component k (T) (g*g⁻¹)).ι.mapIso ((X.component (g*g⁻¹)).counitIso.app e)
    exact ⟨_, ((X.component g).functor.obj U).property,
      FiniteTensorCategory.invertible_of_rightInverse k (t.symm ≪≫ l ≪≫ r)⟩
  · intro s g
    obtain ⟨u,hu,inv⟩ := s g
    let U := (X.component g).inverse.obj ⟨u,hu⟩
    let p : (J g).obj U ≅ u :=
      ((d).component k (T) g).ι.mapIso ((X.component g).counitIso.app ⟨u,hu⟩)
    refine ⟨U,fun h Z => ?_⟩
    obtain ⟨v,⟨q⟩⟩ := (d).factor_of_invertible hu inv ((X.component (g*h)).functor.obj Z).property
    let V := (X.component h).inverse.obj v
    let r : (J h).obj V ≅ v.obj :=
      ((d).component k (T) h).ι.mapIso ((X.component h).counitIso.app v)
    let e := (X.multiplicationIso g h).app (U,V) ≪≫ (p ⊗ᵢ r) ≪≫ q.symm
    exact ⟨V,⟨(J (g*h)).preimageIso e⟩⟩

end InvertibleBimoduleClass.Extension
end CatLib
