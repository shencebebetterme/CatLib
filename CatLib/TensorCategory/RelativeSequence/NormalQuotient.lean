/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:59:41 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.SliceQuotient
public import CatLib.CategoryTheory.Abelian.IndecomposableDecomposition

/-! # Normality tested on indecomposable projectives -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 600000
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {C M N : Type*}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
variable {A B : Type*} [Category.{v} A] [Category.{v} B]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]

open ModuleInternalHom

/-- The quotient formulation of Definition 3.1(ii) at X. -/
def NormalAt (T : DeligneTensorProduct.{v,max (v+1) l} k C M N) (X : B) : Prop :=
  ∃ (Y : B) (p : X ⟶ Y), Epi p ∧ LargestSliceQuotient T ((action B T).map p)

theorem normal_iff_largest : Normal B T ↔ ∀ X : B, NormalAt T X := by
  constructor
  · intro h X
    obtain ⟨Y,p,ep,kY,fac⟩ := h X
    refine ⟨Y,p,ep,largest_of_components T _ ?_ kY fac⟩
    intro m
    exact (actionRight B ((slice T).obj m)).map_epi p
  · intro h X
    obtain ⟨Y,p,ep,l⟩ := h X
    obtain ⟨_,kY,fac⟩ := (largest_iff_components T _).mp l
    exact ⟨Y,p,ep,kY,fac⟩

variable {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]

include k in
/-- To detect membership in a tensor subcategory, it suffices to factor
all maps from indecomposable projectives through objects of the subcategory. -/
theorem image_of_projective_factors (Y : B)
    (h : ∀ (P : B), Projective P → Indecomposable P → ∀ f : P ⟶ Y,
      ∃ (X : A) (p : P ⟶ i.obj X) (g : i.obj X ⟶ Y), p ≫ g = f) : i.essImage Y := by
  let := TensorFunctor.colimits k (F := i)
  let := FiniteRightAdjoint.isLeftAdjoint k i
  let a := Adjunction.ofIsLeftAdjoint i
  let q := a.counit.app Y
  have ep : Epi q := by
    obtain ⟨n,V,ind,⟨u⟩⟩ := (LocallyFinite.finite_length (k := k)
      (Projective.over Y)).exists_indecomposable_decomposition
    let := Projective.of_iso u (inferInstance : Projective (Projective.over Y))
    let e := u.inv ≫ Projective.π Y
    have each (j : Fin n) : ∃ g : V j ⟶ i.obj (i.rightAdjoint.obj Y), g ≫ q = biproduct.ι V j ≫ e := by
      let r : Retract (V j) (⨁ V) := ⟨biproduct.ι V j,biproduct.π V j,by simp⟩
      obtain ⟨X,p,f,t⟩ := h (V j) r.projective (ind j) (biproduct.ι V j ≫ e)
      refine ⟨p ≫ i.map (a.homEquiv X Y f),?_⟩
      rw [Category.assoc,← t]
      exact congrArg (p ≫ ·) ((a.homEquiv X Y).symm_apply_apply f)
    choose g eq using each
    have t : biproduct.desc g ≫ q = e := by
      apply biproduct.hom_ext'
      intro j
      rw [biproduct.ι_desc_assoc,eq]
    let : Epi e := epi_comp u.inv (Projective.π Y)
    exact epi_of_epi_fac t
  exact (TensorFunctor.image_subcategory k i).subquotient
    ⟨_,𝟙 _,q,inferInstance,ep⟩ ⟨_,⟨Iso.refl _⟩⟩

theorem closed_of_projectives (ker : ∀ X, kernel B T X → i.essImage X)
    (h : ∀ X : B, Projective X → Indecomposable X → NormalAt T X) : Closed i T := by
  intro m _ n Y t
  apply image_of_projective_factors (k := k)
  intro P proj ind f
  obtain ⟨Z,p,_,l⟩ := h P proj ind
  obtain ⟨_,kZ,fac⟩ := (largest_iff_components T _).mp l
  obtain ⟨X,⟨u⟩⟩ := ker Z kZ
  obtain ⟨g,hg⟩ := fac m n (actingHomEquiv t P f)
  let q := (actingHomEquiv t Z).symm g
  refine ⟨X,p ≫ u.inv,u.hom ≫ q,?_⟩
  rw [Category.assoc,u.inv_hom_id_assoc]
  apply (actingHomEquiv t P).injective
  refine (t.homEquiv_comp p q).trans ?_
  change (p ⊵ₗ (slice T).obj m) ≫ actingHomEquiv t Z q = _
  rw [show actingHomEquiv t Z q = g from Equiv.apply_symm_apply _ _]
  exact hg

variable [MonoidalLeftAction A M]

/-- Etingof–Gelaki, Lemma 3.3(ii) and the quotient part of (iii). -/
theorem Extends.normal_iff_projectives (e : Extends i T)
    (nz : ∃ m : M, ¬ IsZero m) (ker : ∀ X, kernel B T X → i.essImage X) :
    Normal B T ↔ ∀ X : B, Projective X → Indecomposable X → NormalAt T X :=
  ⟨fun h X _ _ => normal_iff_largest.mp h X,
    fun h => ((e.normal_iff nz).mpr (closed_of_projectives ker h)).1⟩
end CatLib.RelativeSequence
