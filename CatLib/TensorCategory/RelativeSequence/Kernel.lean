/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:39:49 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Action

/-! # Relative normality via internal Homs -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}

/-- The internal Homs between objects of the unit slice belong to A. -/
def Closed (i : A ⥤ B) (T : DeligneTensorProduct.{v,max (v+1) l} k C M N) : Prop :=
  ∀ (m : M), ¬ IsZero m → ∀ (n : M) (Y : B),
    ModuleInternalHom B ((slice T).obj m) ((slice T).obj n) Y → i.essImage Y

variable (e : Extends i T)

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
  [LinearModuleCategory A M k] [LinearModuleCategory B N k] [i.Additive] [i.Monoidal]
  [IsTensorFunctor k i] in
include e in
theorem Extends.kernel_le {X : B} (h : i.essImage X) : kernel B T X := by
  obtain ⟨Y,⟨a⟩⟩ := h
  intro m
  exact ⟨Y ⊙ₗ m,⟨(e.restrict Y m).some.symm ≪≫ (actionRight B ((slice T).obj m)).mapIso a⟩⟩

omit [IsAlgClosed k] [FiniteTensorCategory k A] [FiniteAbelianCategory k M]
  [FiniteAbelianCategory k N] [MonoidalLeftAction A M] [LinearModuleCategory A M k]
  [LinearModuleCategory B N k] [i.Additive] [i.Monoidal] [IsTensorFunctor k i] in
theorem closed_of_normal (nor : Normal B T) (ker : ∀ X, kernel B T X → i.essImage X) :
    Closed i T := by
  intro m _ n Y t
  obtain ⟨Z,p,ep,h,f⟩ := nor Y
  obtain ⟨g,hg⟩ := f m n (actingHomEquiv t Y (𝟙 Y))
  let q := (actingHomEquiv t Z).symm g
  have eq : p ≫ q = 𝟙 Y := by
    apply (actingHomEquiv t Y).injective
    refine (t.homEquiv_comp p q).trans ?_
    change (p ⊵ₗ (slice T).obj m) ≫ actingHomEquiv t Z q = _
    rw [show actingHomEquiv t Z q = g from Equiv.apply_symm_apply _ _]
    exact hg
  have := mono_of_mono_fac eq
  let := isIso_of_mono_of_epi p
  obtain ⟨V,⟨v⟩⟩ := ker Z h
  exact ⟨V,⟨v ≪≫ (asIso p).symm⟩⟩

variable [i.Full]

include k in
private theorem universal_quotient (X : B) :
    ∃ (Y : B) (p : X ⟶ Y), Epi p ∧ i.essImage Y ∧
      ∀ Z, i.essImage Z → ∀ f : X ⟶ Z, ∃ g, p ≫ g = f := by
  let := TensorFunctor.colimits k (F := i)
  let := FiniteRightAdjoint.isLeftAdjoint k i
  let a := (TensorFunctor.leftFromRight (Adjunction.ofIsLeftAdjoint i)).2
  let u := a.unit.app X
  refine ⟨_,factorThruImage u,inferInstance,(TensorFunctor.image_subcategory k i).subquotient
    ⟨_,image.ι u,𝟙 _,inferInstance,inferInstance⟩ ⟨_,⟨Iso.refl _⟩⟩,?_⟩
  rintro Z ⟨W,⟨v⟩⟩ f
  obtain ⟨g,hg⟩ := (a.homEquiv X W).surjective (f ≫ v.inv)
  rw [Adjunction.homEquiv_unit] at hg
  refine ⟨image.ι u ≫ i.map g ≫ v.hom,?_⟩
  rw [← Category.assoc,image.fac,← Category.assoc,show u ≫ i.map g = _ from hg]
  simp

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] [MonoidalLeftAction A M]
  [LinearModuleCategory A M k] in
/-- A single quotient works for all objects of the slice. -/
theorem Closed.quotient (h : Closed i T) (X : B) :
    ∃ (Y : B) (p : X ⟶ Y), Epi p ∧ i.essImage Y ∧
    ∀ m n (f : X ⊙ₗ (slice T).obj m ⟶ (slice T).obj n),
      ∃ g : Y ⊙ₗ (slice T).obj m ⟶ (slice T).obj n, (p ⊵ₗ (slice T).obj m) ≫ g = f := by
  obtain ⟨Y,p,ep,hY,l⟩ := universal_quotient (k := k) (i := i) X
  refine ⟨Y,p,ep,hY,fun m n f => ?_⟩
  by_cases z : IsZero m
  · let : (slice T).Additive := T.tensor.additiveRight _
    let := (actionLeft_exact (M := N) X).1
    exact ⟨0,((actionLeft N X).map_isZero ((slice T).map_isZero z)).eq_of_src _ _⟩
  obtain ⟨Z,⟨t⟩⟩ := exists_rep (C := B) k ((slice T).obj m) ((slice T).obj n)
  obtain ⟨g,hg⟩ := l Z (h m z n Z t) ((actingHomEquiv t X).symm f)
  refine ⟨actingHomEquiv t Y g,?_⟩
  exact (t.homEquiv_comp p g).symm.trans (by rw [hg]; exact Equiv.apply_symm_apply _ _)

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] [LinearModuleCategory A M k] in
include e in
theorem Extends.normal_iff (nz : ∃ m : M, ¬ IsZero m) :
    (Normal B T ∧ ∀ X, i.essImage X ↔ kernel B T X) ↔ Closed i T := by
  refine ⟨fun h => closed_of_normal h.1 (fun X => (h.2 X).mpr),fun h => ⟨?_,?_⟩⟩
  · intro X
    obtain ⟨Y,p,ep,y,l⟩ := h.quotient X
    exact ⟨Y,p,ep,e.kernel_le y,l⟩
  · intro X
    refine ⟨e.kernel_le,fun hx => ?_⟩
    obtain ⟨m,hm⟩ := nz
    obtain ⟨n,⟨v⟩⟩ := hx m
    obtain ⟨Y,p,ep,y,l⟩ := h.quotient X
    obtain ⟨g,hg⟩ := l m n v.inv
    let F := actionRight B ((slice T).obj m)
    let := RingCategory.simpleUnit (C := B) k
    let : F.Additive := Functor.additive_of_preserves_binary_products _
    let : F.Faithful := faithful_of_detects_zero F
      (actionRight_detects_zero (C := B) _ (slice_nonzero hm))
    let : Mono (F.map p) := mono_of_mono_fac hg
    let : Mono p := F.mono_of_mono_map (f := p) inferInstance
    let := isIso_of_mono_of_epi p
    obtain ⟨Z,⟨w⟩⟩ := y
    exact ⟨Z,⟨w ≪≫ (asIso p).symm⟩⟩

end RelativeSequence
end CatLib
