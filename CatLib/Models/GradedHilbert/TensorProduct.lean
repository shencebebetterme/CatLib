/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Models.GradedHilbert.Basic
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # The Hilbert tensor product for a recoupling system

Each allowed channel contributes an orthogonal tensor product of fibers.
Its tensor-product basis puts the usual Hilbert adjoint on all tensor
products of morphisms. Forgetting the bases is a strong monoidal equivalence.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionChannels
open scoped TensorProduct Matrix
namespace CatLib.GradedHilbert
variable {I : Type} [Fintype I] [DecidableEq I] (N : FusionChannels I)

/-- The pairwise tensor bases in the orthogonal direct sum of allowed channels. -/
abbrev tensor (X Y : GradedHilbert I) : GradedHilbert I where
  obj := N.tensor X.obj Y.obj
  index c := Σ p : N.Inputs c, X.index p.1.1 × Y.index p.1.2
  finiteIndex _ := inferInstance
  basis c := Pi.basis fun p : N.Inputs c => (X.basis p.1.1).tensorProduct (Y.basis p.1.2)

/-- The unit vector of the Hilbert tensor unit. -/
abbrev tensorUnit : GradedHilbert I where
  obj := N.tensorUnit ℂ
  index c := PLift (N.unit = c)
  finiteIndex _ := inferInstance
  basis c := Pi.basisFun ℂ (PLift (N.unit = c))

theorem tensor_basis (X Y : GradedHilbert I) {a b c : I} (h : N.allows a b c)
    (u : X.index a) (v : Y.index b) :
    (tensor N X Y).basis c ⟨⟨(a,b),h⟩,(u,v)⟩ =
      N.pure X.obj Y.obj a b c (X.basis a u) (Y.basis b v) := by
  calc
    _ = Pi.single (⟨(a,b),h⟩ : N.Inputs c)
          ((X.basis a u) ⊗ₜ[ℂ] (Y.basis b v)) :=
      (Pi.basis_apply _ _).trans (congrArg _ (Module.Basis.tensorProduct_apply _ _ _ _))
    _ = _ := by rw [FusionChannels.pure, dite_eq_left h]; rfl

/-- A homogeneous coordinate extended by zero to all other grades. -/
def coord (X : GradedHilbert I) {a b : I} (v : Fiber X.obj a) (j : X.index b) : ℂ :=
  if h : a = b then (X.basis b).repr (h ▸ v) j else 0

omit [Fintype I] in
@[simp] theorem coord_same (X : GradedHilbert I) {a : I} (v : Fiber X.obj a) (j : X.index a) :
    coord X v j = (X.basis a).repr v j := by simp [coord]

open scoped Classical in
omit [Fintype I] in
theorem coord_basis (X : GradedHilbert I) {a b : I} (i : X.index a) (j : X.index b) :
    coord X (X.basis a i) j =
      if (⟨a,i⟩ : Σ l, X.index l) = ⟨b,j⟩ then 1 else 0 := by
  classical
  by_cases eq : a = b
  · subst b
    simp [coord, Finsupp.single_apply]
  · have ne : (⟨a,i⟩ : Σ l, X.index l) ≠ ⟨b,j⟩ := fun h => eq (congrArg Sigma.fst h)
    simp [coord,eq,ne]

theorem tensor_repr_pure (X Y : GradedHilbert I) {a b a' b' c : I}
    (h' : N.allows a' b' c) (x : Fiber X.obj a) (y : Fiber Y.obj b)
    (u : X.index a') (v : Y.index b') :
    ((tensor N X Y).basis c).repr (N.pure X.obj Y.obj a b c x y) ⟨⟨(a',b'),h'⟩,(u,v)⟩ =
      coord X x u * coord Y y v := by
  classical
  change (((X.basis a').tensorProduct (Y.basis b')).repr
    (N.pure X.obj Y.obj a b c x y ⟨(a',b'),h'⟩)) (u,v) = _
  by_cases h : N.allows a b c
  · have ev : N.pure X.obj Y.obj a b c x y =
        Pi.single (⟨(a,b),h⟩ : N.Inputs c) (x ⊗ₜ[ℂ] y) := by
      rw [FusionChannels.pure, dite_eq_left h]; rfl
    rw [ev]
    by_cases ha : a = a'
    · subst a'
      by_cases hb : b = b'
      · subst b'
        rw [Pi.single_eq_same, Module.Basis.tensorProduct_repr_tmul_apply]
        simp [mul_comm]
      · have ne : (⟨(a,b'),h'⟩ : N.Inputs c) ≠ ⟨(a,b),h⟩ := by
          intro eq
          exact hb ((congrArg (fun t : N.Inputs c => t.1.2) eq).symm)
        rw [Pi.single_eq_of_ne ne]
        simp [coord, hb]
    · have ne : (⟨(a',b'),h'⟩ : N.Inputs c) ≠ ⟨(a,b),h⟩ := by
        intro eq
        exact ha ((congrArg (fun t : N.Inputs c => t.1.1) eq).symm)
      rw [Pi.single_eq_of_ne ne]
      simp [coord, ha]
  · have ev : N.pure X.obj Y.obj a b c x y ⟨(a',b'),h'⟩ = 0 := by
      rw [FusionChannels.pure, dite_eq_right h]; rfl
    rw [ev]
    by_cases ha : a = a'
    · subst a'
      have hb : b ≠ b' := fun eq => h (eq.symm ▸ h')
      simp [coord, hb]
    · simp [coord, ha]

/-- Give the tensor product of graded Hilbert spaces the original recoupling associator. -/
@[instance_reducible] def monoidalStruct {N : FusionChannels I} (A : N.Recoupling ℂ) :
    MonoidalCategoryStruct (GradedHilbert I) where
  tensorObj := tensor N
  tensorUnit := tensorUnit N
  tensorHom f g := InducedCategory.homMk (N.tensorHom (forget.map f) (forget.map g))
  whiskerLeft X _ _ g := InducedCategory.homMk (N.tensorHom (𝟙 X.obj) (forget.map g))
  whiskerRight f X := InducedCategory.homMk (N.tensorHom (forget.map f) (𝟙 X.obj))
  associator X Y Z := InducedCategory.isoMk (FusionChannels.associator A X.obj Y.obj Z.obj)
  leftUnitor X := InducedCategory.isoMk (N.leftUnitor X.obj)
  rightUnitor X := InducedCategory.isoMk (N.rightUnitor X.obj)

variable {N} (A : N.Recoupling ℂ)

/-- Forget the homogeneous Hilbert bases, with the target's chosen recoupling. -/
def toRecoupling : GradedHilbert I ⥤ A.Space where
  obj := obj
  map f := forget.map f

instance : (toRecoupling A).Faithful where
  map_injective h := InducedCategory.hom_ext h

instance : (toRecoupling A).Full where
  map_surjective f := ⟨InducedCategory.homMk f, rfl⟩

instance : (toRecoupling A).EssSurj where
  mem_essImage V := ⟨ofGraded V, ⟨Iso.refl _⟩⟩

instance : (toRecoupling A).IsEquivalence := {}

/-- The identity comparison maps identify all underlying tensor products. -/
def inducingData :
    letI := monoidalStruct A
    Monoidal.InducingFunctorData (toRecoupling A) := by
  letI := monoidalStruct A
  refine { μIso := fun _ _ => Iso.refl _, εIso := Iso.refl _, whiskerLeft_eq := ?_,
           whiskerRight_eq := ?_, tensorHom_eq := ?_, associator_eq := ?_, leftUnitor_eq := ?_,
           rightUnitor_eq := ?_ }
  all_goals intros; simp
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · rename_i X Y Z
    let X' : A.Space := X.obj
    let Y' : A.Space := Y.obj
    let Z' : A.Space := Z.obj
    change (α_ X' Y' Z').hom = 𝟙 _ ≫ 𝟙 (X' ⊗ Y') ▷ Z' ≫ (α_ X' Y' Z').hom
    simp
  · rename_i X
    let X' : A.Space := X.obj
    change (λ_ X').hom = 𝟙 _ ≫ 𝟙 (𝟙_ A.Space) ▷ X' ≫ (λ_ X').hom
    simp
  · rename_i X
    let X' : A.Space := X.obj
    change (ρ_ X').hom = 𝟙 _ ≫ X' ◁ 𝟙 (𝟙_ A.Space) ≫ (ρ_ X').hom
    simp

/-- The Hilbert bases yield an actual monoidal category. -/
@[instance_reducible] def monoidal : MonoidalCategory (GradedHilbert I) :=
  letI := monoidalStruct A
  Monoidal.induced (toRecoupling A) (inducingData A)

/-- The equivalence forgetting the Hilbert bases is strong monoidal. -/
@[instance_reducible] def forget_monoidal :
    letI := monoidal A
    (toRecoupling A).Monoidal :=
  letI := monoidalStruct A
  Monoidal.fromInducedMonoidal (toRecoupling A) (inducingData A)

end CatLib.GradedHilbert
