/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:01:58 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.LocalBraiding
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Commutative algebras over a condensate

The lax braided forgetful functor multiplies a local algebra by first taking
the relative tensor quotient. Its internal unit specifies the extension map
`A → B`. Conversely a map of commutative algebras gives a local action on
its target by restriction of scalars. See DMNO, §3.6.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits MonObj BraidedCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

namespace RightModuleObject
variable {A B M : C} [MonObj A] [MonObj B]

/-- Restriction along an algebra map `u : A → B` sends `ρ` to `ρ ∘ (id ⊗ u)`. -/
def restrict (r : RightModuleObject B M) (u : A ⟶ B) [IsMonHom u] : RightModuleObject A M where
  act := M ◁ u ≫ r.act
  unit := by rw [← whiskerLeft_comp_assoc, IsMonHom.one_hom, r.unit]
  assoc := by
    rw [← whiskerLeft_comp_assoc, IsMonHom.mul_hom, whiskerLeft_comp, Category.assoc, r.assoc]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← whisker_exchange_assoc r.act u]
    simp only [MonoidalCategory.tensorHom_def, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc]

/-- Multiplication makes `B` its own regular right module. -/
def regular (B : C) [MonObj B] : RightModuleObject B B where
  act := μ[B]
  unit := MonObj.mul_one B
  assoc := by rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]

omit [MonObj A] in
/-- An algebra map over `A` intertwines the restricted regular actions. -/
theorem regular_map {D : C} [MonObj D] (u : A ⟶ B) (v : A ⟶ D)
    (f : B ⟶ D) [IsMonHom f] (w : u ≫ f = v) :
    f ▷ A ≫ D ◁ v ≫ μ[D] = (B ◁ u ≫ μ[B]) ≫ f := by
  rw [Category.assoc, IsMonHom.mul_hom, ← w, whiskerLeft_comp]
  simp only [MonoidalCategory.tensorHom_def, Category.assoc, ← whisker_exchange_assoc]

end RightModuleObject

variable [BraidedCategory C]

namespace LocalModules

/-- A commutative algebra extension acts locally on its target, with action `b·a = b u(a)`. -/
def ofExtension {A B : C} [MonObj A] [MonObj B] [IsCommMonObj B]
    (u : A ⟶ B) [IsMonHom u] : LocalModules A where
  obj := RightModules.ofAction ((RightModuleObject.regular B).restrict u)
  property := by
    apply (isLocalModule_iff _).2
    change (β_ A B).hom ≫ B ◁ u ≫ μ[B] = (β_ B A).inv ≫ B ◁ u ≫ μ[B]
    rw [← braiding_naturality_left_assoc, ← braiding_inv_naturality_left_assoc]
    simp

variable (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The canonical functor `C_A⁰ → C` is lax braided, with the quotient as tensorator. -/
instance forgetLaxBraided : (forget A).LaxBraided where
  braided M N := by simp only [forget_tensorator]; exact quotient_braiding A M N

/-- Forgetting a commutative local algebra composes its product with `B ⊗ B → B ⊗_A B`. -/
def ambientAlgebra : CommMon (LocalModules A) ⥤ CommMon C := (forget A).mapCommMon

@[reassoc] theorem ambientAlgebra_mul (B : CommMon (LocalModules A)) :
    μ[((ambientAlgebra A).obj B).X] = RightModules.tensorQuotient B.X.obj B.X.obj ≫
      (forget A).map μ[B.X] := by
  change Functor.LaxMonoidal.μ (forget A) _ _ ≫ _ = _
  rw [forget_tensorator]
  rfl

@[reassoc] theorem quotient_rightUnitor (M : RightModules A) :
    RightModules.tensorQuotient M (𝟙_ (RightModules A)) ≫ (ρ_ M).hom.f = M.a := by
  change coequalizer.π _ _ ≫ (colimMap _ ≫ coequalizer.desc _ _) ≫ 𝟙 _ = _
  rw [Category.comp_id, ← Category.assoc]
  change (colimit.ι _ WalkingParallelPair.one ≫ colimMap _) ≫ _ = _
  rw [ι_colimMap, Category.assoc, coequalizer.π_desc]
  simp
  change M.A ◁ 𝟙 A ≫ M.a = M.a
  simp

/-- For a local algebra, its underlying right action is multiplication by the
internal unit `u : A → B`, so `ρ_B = μ_B ∘ (id ⊗ u)`. -/
theorem action_eq_extension (B : CommMon (LocalModules A)) :
    B.X.obj.A ◁ (forget A).map η[B.X] ≫ μ[((ambientAlgebra A).obj B).X] = B.X.obj.a := by
  rw [ambientAlgebra_mul]
  have nat := Functor.LaxMonoidal.μ_natural_right (forget A) B.X η[B.X]
  simp only [forget_tensorator] at nat
  rw [← Category.assoc]
  erw [nat]
  rw [Category.assoc, ← Functor.map_comp, MonObj.mul_one]
  exact quotient_rightUnitor A B.X.obj

/-- The unit of the local algebra is the algebra homomorphism from the condensate. -/
def extensionMap (B : CommMon (LocalModules A)) : CommMon.mk A ⟶ (ambientAlgebra A).obj B := by
  let u := (forget A).map η[B.X]
  apply CommMon.homMk
  refine {hom := u, isMonHom_hom := ⟨?_, ?_⟩}
  · change η[A] ≫ u = Functor.LaxMonoidal.ε (forget A) ≫ u
    change η[A] ≫ u = ((η[A] ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _) ≫ u
    simp
  · change μ[A] ≫ u = (u ⊗ₘ u) ≫ μ[((ambientAlgebra A).obj B).X]
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
    erw [action_eq_extension A B]
    exact (RightModules.hom_comm A η[B.X].hom).symm

/-- A commutative algebra in `C_A⁰` gives a commutative algebra under `A` in `C`.
An algebra map in `C_A⁰` preserves the extension map because it preserves the unit. -/
def toExtensions : CommMon (LocalModules A) ⥤ Under (CommMon.mk A) where
  obj B := Under.mk (extensionMap A B)
  map {B D} f := Under.homMk ((ambientAlgebra A).map f) (by
    apply CommMon.hom_ext
    change (forget A).map η[B.X] ≫ (forget A).map f.hom.hom = (forget A).map η[D.X]
    rw [← Functor.map_comp, IsMonHom.one_hom])

/-- Every ambient map of extensions lifts uniquely through the relative tensor
quotient to a map of local algebras. -/
def toExtensionsFullyFaithful : (toExtensions A).FullyFaithful where
  preimage {B D} f := by
    let g := f.right.hom.hom
    let u := (forget A).map η[B.X]
    let v := (forget A).map η[D.X]
    have w : u ≫ g = v := congrArg (fun z => z.hom.hom) (Under.w f)
    have mult := @RightModuleObject.regular_map _ _ _ A ((ambientAlgebra A).obj B).X
      _ ((ambientAlgebra A).obj D).X _ u v g f.right.hom.isMonHom_hom w
    have lin : g ▷ A ≫ D.X.obj.a = B.X.obj.a ≫ g := by
      rw [← action_eq_extension A D, ← action_eq_extension A B]
      exact mult
    let m : B.X ⟶ D.X := (IsLocalModule A).homMk ⟨g, lin⟩
    apply CommMon.homMk
    refine {hom := m, isMonHom_hom := ⟨(forget A).map_injective ?_, (forget A).map_injective ?_⟩}
    · rw [Functor.map_comp]
      exact w
    · apply (cancel_epi (RightModules.tensorQuotient B.X.obj B.X.obj)).mp
      rw [Functor.map_comp, Functor.map_comp]
      have nat := Functor.LaxMonoidal.μ_natural (forget A) m m
      simp only [forget_tensorator] at nat
      rw [← Category.assoc, ← Category.assoc, ← nat, Category.assoc]
      have prod : μ[((ambientAlgebra A).obj B).X] ≫ g =
          (g ⊗ₘ g) ≫ μ[((ambientAlgebra A).obj D).X] := IsMonHom.mul_hom f.right.hom.hom
      rw [ambientAlgebra_mul, ambientAlgebra_mul] at prod
      simp only [Category.assoc] at prod ⊢
      exact prod
  preimage_map _ := by apply CommMon.hom_ext; rfl
  map_preimage _ := by ext; rfl

end LocalModules
end CatLib
