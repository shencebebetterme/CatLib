/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:36:01 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ScalarExtension.Model
public import CatLib.CategoryTheory.Linear.Specialization.Iso
public import CatLib.CategoryTheory.Linear.Specialization.Realization

/-! # Faithful scalar extension on Witt groups -/

@[expose] public section
noncomputable section
namespace CatLib.Witt.ChangeField
open CategoryTheory MonoidalCategory DeligneTensorProduct ScalarExtension
open scoped Classical ScalarExtension TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
attribute [local instance] Abelian.hasFiniteBiproducts

variable {K : Type} (L : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field L] [IsAlgClosed L] [CharZero L] [Algebra K L]

attribute [local instance] extended ScalarExtension.linear
set_option synthInstance.maxHeartbeats 180000
variable {X Y Z : Model K}

def inclusion (F : X.C ⥤ Y.C) [F.Additive] [F.Linear K] (p : F.FullyFaithful) :
    Realizes K L (F ⋙ ScalarExtension.of K L Y.C) where
  hom U V := LinearEquiv.baseChange K L _ _ (LinearEquiv.ofBijective
    (F.mapLinearMap K) (p.map_bijective U V))
  map _ := rfl

def product (p : Product X Y Z) : Product (model L X) (model L Y) (model L Z) where
  F := (inclusion L p.F p.ff).lift
  G := (inclusion L p.G p.gg).lift
  ff := Functor.FullyFaithful.ofFullyFaithful _
  gg := Functor.FullyFaithful.ofFullyFaithful _
  centralizer W := by
    let J := ScalarExtension.of K L Z.C
    change ScalarExtension K L Z.C at W
    constructor
    · rintro ⟨V,⟨i⟩⟩ U
      change ScalarExtension K L X.C at U
      change ScalarExtension K L Y.C at V
      have a := (p.centralizer (p.G.obj V.right)).mp ⟨V.right,⟨Iso.refl _⟩⟩ U.right
      exact ((centralizes_map_iff J _ _).mpr a).of_mono_right i.inv
    intro a
    have b : p.G.essImage W.right := (p.centralizer _).mpr fun U =>
      (centralizes_map_iff J _ _).mp (a ((ScalarExtension.of K L X.C).obj U))
    obtain ⟨V,⟨e⟩⟩ := b
    exact ⟨(ScalarExtension.of K L Y.C).obj V,⟨J.mapIso e⟩⟩

def comparison {B C : Type 1} [Category.{0} B] [Category.{0} C]
    [BraidedFusionCategory L B] [BraidedFusionCategory L C]
    (F : B ⥤ C) [F.Additive] [F.Linear L] [F.Braided] [F.Full] [F.Faithful] [F.EssSurj] :
    LinearBraidedEquivalence L B C := by
  let : F.IsEquivalence := {}
  exact { equiv := F.asEquivalence
          braided := (inferInstance : F.Braided)
          linear := (inferInstance : F.Linear L)
          additive := (inferInstance : F.Additive) }

def congr (e : LinearBraidedEquivalence K X.C Y.C) :
    LinearBraidedEquivalence L (model L X).C (model L Y).C :=
  comparison L (inclusion L e.equiv.functor e.equiv.fullyFaithfulFunctor).lift

def embedding : WittGroup K →+ WittGroup L :=
  descend (fun X => classOf (model L X)) {
    equiv X Y e := of_equivalence (congr (X:=X) (Y:=Y) L e)
    add _ _ _ p := (product L p).add
    zero B := (zero L (center K B)).mpr (center_zero K B) }

@[simp] theorem embedding_class (X : Model K) :
    embedding L (classOf X) = classOf (model L X) :=
  descend_classOf _ _ _

theorem injective : Function.Injective (embedding (K:=K) L) := by
  intro x y e
  obtain ⟨T,_,h⟩ := exists_anisotropic (x-y)
  apply sub_eq_zero.mp
  rw [← h,← zero L,← embedding_class,h,map_sub,e,sub_self]

end CatLib.Witt.ChangeField
