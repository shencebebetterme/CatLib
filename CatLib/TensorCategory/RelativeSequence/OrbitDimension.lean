/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:02:49 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.IntegralRatio
public import CatLib.TensorCategory.DominantEquivalence

/-! # Recognizing regular orbits by the dimension of an internal end -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts

open ModuleWeight ModuleInternalHom

universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}

omit [FiniteAbelianCategory k N] in
/-- An internal end of FP dimension one suffices for fullness of the
orbit. Its unit is invertible, hence every map into a translate is
induced by a map of acting objects. -/
theorem orbit_full_of_dimension {x : N} (hx : ¬ IsZero x) {H : B}
    (a : ModuleInternalHom B x x H) (dim : fpDim k H = 1) :
    (actionRight B x).Full := by
  let := RingCategory.simpleUnit (C := B) k
  let p := a.homEquiv.symm (λₗ[B] x).hom
  have h : p ⊵ₗ x ≫ a.eval = (λₗ[B] x).hom :=
    (a.homEquiv_eq p).symm.trans (Equiv.apply_symm_apply _ _)
  have ne : p ≠ 0 := by
    intro z
    let : (actionRight B x).Additive := Functor.additive_of_preserves_binary_products _
    change (actionRight B x).map p ≫ _ = _ at h
    rw [z,Functor.map_zero,zero_comp] at h
    exact hx ((IsZero.iff_id_eq_zero _).mpr (by rw [← (λₗ[B] x).inv_hom_id,← h,comp_zero]))
  let := mono_of_nonzero_from_simple ne
  let := isIso_of_mono_of_fpDim_eq k p (by rw [fpDim_unit,dim])
  constructor
  intro X Y f
  let t := a.actTarget Y (Yᘁ)
  let g := t.homEquiv.symm f
  have hg : g ⊵ₗ x ≫ t.eval = f := (t.homEquiv_eq g).symm.trans (Equiv.apply_symm_apply _ _)
  refine ⟨g ≫ (Y ◁ inv p) ≫ (ρ_ Y).hom,?_⟩
  change (_ ≫ _ ≫ _) ⊵ₗ x = _
  rw [← hg,comp_actionHomLeft,comp_actionHomLeft,rightUnitor_actionHom,← h]
  dsimp only [t]
  rw [actTarget_eval,actionHomRight_comp,whiskerLeft_actionHomLeft]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,← actionHomRight_comp_assoc,
    ← comp_actionHomLeft,IsIso.inv_hom_id,id_actionHomLeft,actionHomRight_id,Category.id_comp]

/-- A transitive extension of the expected dimension over a regular
orbit is regular at the unit slice. This uses the objectwise extension
conditions alone. -/
theorem Extends.regular_orbit (e : Extends i T) (ta : TransitiveAction A M)
    (tb : TransitiveAction B N) (x : M) (hx : ¬ IsZero x)
    [(actionRight A x).Full] [(actionRight A x).Faithful]
    (d : globalFPDim k B = globalFPDim k A * globalFPDim k C) :
    (actionRight B ((slice T).obj x)).IsEquivalence := by
  choose U t using fun n => exists_rep (C := A) k x n
  choose V u using fun n => exists_rep (C := B) k ((slice T).obj x) n
  let a := fun n => (t n).some
  let b := fun n => (u n).some
  have r := e.ratio a b ta tb hx x
  rw [fpDim_iso k ((a x).uniqueUpToIso (unitEnd A x)),fpDim_unit,mul_one] at r
  have pos := mul_pos (QuasiTensorStructure.global_dimension_pos (D := A) k)
    (QuasiTensorStructure.global_dimension_pos (D := C) k)
  have hd : fpDim k (V ((slice T).obj x)) = 1 :=
    mul_left_cancel₀ pos.ne' (by rw [mul_one,← r,d])
  let := orbit_full_of_dimension (slice_nonzero hx) (b _) hd
  let F := actionRight B ((slice T).obj x)
  let := RingCategory.simpleUnit (C := B) k
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let : F.Faithful := faithful_of_detects_zero F
    (actionRight_detects_zero (C := B) _ (slice_nonzero hx))
  have gen := (generator_iff_composition_factors k (ModuleWeight.exact k tb)
    ((slice T).obj x)).mpr (fun s => tb _ (slice_nonzero hx) s.rep)
  let := essSurj_of_full_of_quotients F gen
  exact {}

end CatLib.RelativeSequence
