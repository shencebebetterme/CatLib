/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:34:25 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Strong
public import CatLib.FusionCategory.Grading.ComponentBimodule
public import CatLib.TensorCategory.Module.RegularModuleFunctors

/-! # Recognizing crossed products by the regular module

A homogeneous component is equivalent to the regular left module over
the neutral component precisely when it contains an invertible object.
See Galindo, *Crossed product tensor categories*, §§3 and 6.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)
attribute [local instance] neutralFusionCategory
open MonoidalLeftAction
open scoped MonoidalLeftAction
local notation "D" => γ.Component 1
variable {g : G}

/-- Tensoring with an invertible of degree `g` identifies the regular
module with the degree-`g` component. -/
def regularComponent (X : γ.Component g) (h : IsTensorInvertible X.obj) :
    ModuleEquivalence (D) (D) (γ.Component g) := by
  let F := actionRight (D) X
  let := h.isEquivalence_tensorRight
  refine { toModuleFunctor := actionRightModuleFunctor X
           isEquivalence := (show F.IsEquivalence from ?_) }
  refine { full := ⟨?_⟩, faithful := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro m p f f' eq
    exact (γ.component k C 1).hom_ext ((tensorRight X.obj).map_injective
      (show (tensorRight X.obj).map f.hom = (tensorRight X.obj).map f'.hom from
        congrArg (γ.component k C g).ι.map eq))
  · intro m p f
    let a := (tensorRight X.obj).preimage (X := m.obj) (Y := p.obj) f.hom
    exact ⟨(γ.component k C 1).homMk a,
      (γ.component k C g).hom_ext ((tensorRight X.obj).map_preimage f.hom)⟩
  · intro Z
    let m : D := ⟨Z.obj ⊗ X.objᘁ, γ.neutral_tensor_rightDual Z X⟩
    let := (h.pairing_isIso (X.objᘁ : C)).1
    exact ⟨m, ⟨(γ.component k C g).isoMk ((α_ Z.obj (X.objᘁ : C) X.obj) ≪≫
      (Iso.refl Z.obj ⊗ᵢ asIso (ε_ X.obj (X.objᘁ : C))) ≪≫ ρ_ Z.obj)⟩⟩

/-- A full orbit functor forces the internal end `X ⊗ Xᘁ` to embed
in the unit. A nonzero such object is therefore invertible. -/
theorem invertible_of_full_component (X : γ.Component g) [Simple X]
    [(actionRight (D) X).Full] : IsTensorInvertible X.obj := by
  let := γ.simple_underlying X
  let := FusionCategory.simpleUnit (C := C) k
  let A : D := ⟨X.obj ⊗ X.objᘁ, γ.neutral_tensor_rightDual X X⟩
  let E (Y : C) := tensorRightHomEquiv Y X.obj (X.objᘁ) X.obj
  let F := actionRight (D) X
  let z := (E A.obj).symm (𝟙 A.obj)
  let b : F.obj A ⟶ F.obj (𝟙_ (D)) := (γ.component k C g).homMk (z ≫ (λ_ X.obj).inv)
  let f := (F.preimage b).hom
  have eq : f ▷ X.obj = z ≫ (λ_ X.obj).inv := congrArg InducedCategory.Hom.hom (F.map_preimage b)
  let a := E (𝟙_ C) (λ_ X.obj).hom
  have r : f ≫ a = 𝟙 A.obj := by
    apply (E A.obj).symm.injective
    change (tensorRightHomEquiv _ _ _ _).symm (f ≫ (tensorRightHomEquiv _ _ _ _) (λ_ X.obj).hom) = z
    rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply, eq, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  let := IsSplitMono.mk' (f := f) ⟨a,r⟩
  let := (coevaluation_mono_evaluation_epi X.obj (X.objᘁ : C) (id_nonzero _)).1
  have nz : f ≠ 0 := by
    intro h
    have zero : 𝟙 A.obj = 0 := r.symm.trans (by rw [h,zero_comp])
    apply id_nonzero (𝟙_ C)
    apply (cancel_mono (η_ X.obj (X.objᘁ : C))).mp
    rw [Category.id_comp, zero_comp]
    exact (IsZero.iff_id_eq_zero _ |>.mpr zero).eq_of_tgt _ _
  let := (Simple.mono_isIso_iff_nonzero _).mpr nz
  exact FiniteTensorCategory.invertible_of_rightInverse k (asIso f)

theorem unit_image_invertible (F : ModuleEquivalence (D) (D) (γ.Component g)) :
    IsTensorInvertible (F.toFunctor.obj (𝟙_ (D))).obj := by
  let := FusionCategory.simpleUnit (C := D) k
  let := simple_obj F.toFunctor (𝟙_ (D))
  let e := ModuleFunctor.forget.mapIso
    (ModuleFunctor.regularComparison F.toModuleFunctor)
  let : (ModuleFunctor.forget.obj F.toModuleFunctor).IsEquivalence := F.isEquivalence
  let : (actionRight (D) (F.toFunctor.obj (𝟙_ (D)))).IsEquivalence :=
    Functor.isEquivalence_of_iso e.symm
  exact γ.invertible_of_full_component _

theorem strong_iff_regular : γ.IsStrong ↔
    ∀ g : G, Nonempty (ModuleEquivalence (D) (D) (γ.Component g)) := by
  rw [strong_iff]
  exact forall_congr' fun g => ⟨fun ⟨X,hx,h⟩ => ⟨γ.regularComponent ⟨X,hx⟩ h⟩,
    fun ⟨F⟩ => ⟨_, (F.toFunctor.obj (𝟙_ (D))).property, γ.unit_image_invertible F⟩⟩

end CatLib.FusionGrading
