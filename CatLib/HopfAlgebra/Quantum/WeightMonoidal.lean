/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:48:04 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightModule
public import CatLib.HopfAlgebra.Quantum.DividedPowerHopf
public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal

/-! # Tensor products of integrally graded representations

The sum grading is compatible with tensor products of maps and all
coherence isomorphisms of the representation category.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open CategoryTheory MonoidalCategory Module TensorProduct
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u
variable {k ι : Type u} [Field k] [CharZero k] {D : Datum k ι}

/-- Addition of integral degrees on tensor products. -/
def tensor (X Y : WeightModule D) : WeightModule D :=
  ⟨X.obj ⊗ Y.obj, X.Index × Y.Index, X.p.tensor Y.p⟩

/-- The trivial module concentrated in degree zero. -/
def unit (D : Datum k ι) : WeightModule D :=
  ⟨𝟙_ _, PUnit.{u+1}, WeightBasis.unit D⟩

/-- Tensor products preserve the support condition on maps. -/
def tensorMap {X X' Y Y' : WeightModule D} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensor X Y ⟶ tensor X' Y' :=
  homMk (f.val ⊗ₘ g.val) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change (X'.p.basis.tensorProduct Y'.p.basis).repr
      (TensorProduct.map f.val.hom.hom g.val.hom.hom
        ((X.p.basis.tensorProduct Y.p.basis) (a,b))) (c,d) ≠ 0 at h
    rw [Basis.tensorProduct_apply, TensorProduct.map_tmul,
      Basis.tensorProduct_repr_tmul_apply, smul_eq_mul] at h
    exact congrArg₂ (· + ·) (preserves f a c (right_ne_zero_of_mul h))
      (preserves g b d (left_ne_zero_of_mul h)))

omit [CharZero k] in
private theorem support_of_eq {M : Type u} [AddCommGroup M] [Module k M] {α : Type u}
    (b : Basis α k M) (i j : α) (x : M) (e : x = b i) (h : b.repr x j ≠ 0) : j = i := by
  subst x
  by_contra hn
  simp [Ne.symm hn] at h

def associatorIso (X Y Z : WeightModule D) :
    tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) :=
  isoMk (α_ X.obj Y.obj Z.obj) ((mem_iff _).mpr (by
    rintro ⟨⟨a,b⟩,c⟩ j h
    have e := support_of_eq _ (a,b,c) j _ (by
      change TensorProduct.assoc k X.obj.V Y.obj.V Z.obj.V
        (((X.p.basis.tensorProduct Y.p.basis).tensorProduct Z.p.basis) ((a,b),c)) =
        (X.p.basis.tensorProduct (Y.p.basis.tensorProduct Z.p.basis)) (a,b,c)
      simp) h
    subst j
    exact (add_assoc (X.p.degree a) (Y.p.degree b) (Z.p.degree c)).symm))

def leftUnitorIso (X : WeightModule D) : tensor (unit D) X ≅ X :=
  isoMk (λ_ X.obj) ((mem_iff _).mpr (by
    rintro ⟨⟨⟩,a⟩ j h
    have e := support_of_eq X.p.basis a j _ (by
      change TensorProduct.lid k X.obj.V
        (((Basis.singleton PUnit.{u+1} k).tensorProduct X.p.basis) (PUnit.unit,a)) = _
      simp) h
    subst j
    exact (zero_add (X.p.degree a)).symm))

def rightUnitorIso (X : WeightModule D) : tensor X (unit D) ≅ X :=
  isoMk (ρ_ X.obj) ((mem_iff _).mpr (by
    rintro ⟨a,⟨⟩⟩ j h
    have e := support_of_eq X.p.basis a j _ (by
      change TensorProduct.rid k X.obj.V
        ((X.p.basis.tensorProduct (Basis.singleton PUnit.{u+1} k)) (a,PUnit.unit)) = _
      simp) h
    subst j
    exact (add_zero (X.p.degree a)).symm))

@[instance_reducible] def monoidalStruct : MonoidalCategoryStruct (WeightModule D) where
  tensorObj := tensor
  tensorUnit := unit D
  tensorHom := tensorMap
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

attribute [local instance] monoidalStruct

def inducingData : Monoidal.InducingFunctorData (forget D) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq X _ _ f := by
    change (𝟙 X.obj ⊗ₘ f.val) = 𝟙 _ ≫ X.obj ◁ f.val ≫ 𝟙 _
    simp
  whiskerRight_eq f Y := by
    change (f.val ⊗ₘ 𝟙 Y.obj) = 𝟙 _ ≫ f.val ▷ Y.obj ≫ 𝟙 _
    simp
  tensorHom_eq f g := by
    change (f.val ⊗ₘ g.val) = 𝟙 _ ≫ (f.val ⊗ₘ g.val) ≫ 𝟙 _
    simp
  associator_eq X Y Z := by
    simp
    change (α_ X.obj Y.obj Z.obj).hom =
      𝟙 _ ≫ 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ (α_ X.obj Y.obj Z.obj).hom
    simp
  leftUnitor_eq X := by
    simp
    change (λ_ X.obj).hom =
      𝟙 _ ≫ 𝟙 (𝟙_ (FiniteModuleRep k (Specialized D))) ▷ X.obj ≫ (λ_ X.obj).hom
    simp
  rightUnitor_eq X := by
    simp
    change (ρ_ X.obj).hom =
      𝟙 _ ≫ X.obj ◁ 𝟙 (𝟙_ (FiniteModuleRep k (Specialized D))) ≫ (ρ_ X.obj).hom
    simp

instance : MonoidalCategory (WeightModule D) := Monoidal.induced _ inducingData

instance : (forget D).Monoidal :=
  (Monoidal.fromInducedCoreMonoidal (forget D) (inducingData (D := D))).toMonoidal

instance : MonoidalPreadditive (WeightModule D) := monoidalPreadditive_of_faithful (forget D)

instance : MonoidalLinear k (WeightModule D) := MonoidalLinear.ofFaithful k (forget D)

end CatLib.QuantumGroup.Lusztig.WeightModule
