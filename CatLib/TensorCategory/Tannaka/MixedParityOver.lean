/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:08:43 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.MixedMonoidalOver
public import CatLib.TensorCategory.Tannaka.MixedSignsOver

/-! # Evenness of comparisons over an extension field

The off-diagonal coefficients have square zero. Evenness therefore
holds over every field receiving a character of the mixed algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient.Mixed

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
open Tannaka Tannaka.FieldExtension
set_option backward.isDefEq.respectTransparency false

universe u
variable {K Ω : Type u} [Field K] [Field Ω] {C : Type*} [Category* C] [MonoidalCategory C]
    (F G : C ⥤ ModuleCat.{u} K) [F.Monoidal] [G.Monoidal] [HasColimit (mixedDual F G)]
    [EssentiallySmall.{u} C] [Abelian C] [PreservesFiniteLimits F] [F.Additive] [G.Additive]
    [∀ X, FiniteDimensional K (G.obj X)] (χ : Mixed F G →+* Ω)

variable {k : Type*} [Field k] [Algebra k K] [Linear k C] [NeZero (2 : K)]
  [BraidedCategory C] {F G} {z : TensorAut F} {t : TensorAut G}
  (hF : IsSuperFiberFunctorOver k F z) (hG : IsSuperFiberFunctorOver k G t)

include hF hG

omit [∀ X, FiniteDimensional K (G.obj X)] in
theorem character_even_over (X : C) (x : F.obj X) (φ : Dual K (G.obj X)) :
    χ (mixedCoeff F G X ((z.asIso.hom.hom.app X).hom x) φ) =
      χ (mixedCoeff F G X x (φ.comp (t.asIso.hom.hom.app X).hom)) := by
  have off (i j : Bool) (h : i ≠ j) : χ (entryOver z t X i j x φ) = 0 := by
    have a := (signedOver hF hG).odd_square (k := K) (x := entryOver z t X i j x φ)
      ⟨X,x,φ,rfl⟩ h
    exact mul_self_eq_zero.mp ((map_mul χ _ _).symm.trans ((congrArg χ a).trans (map_zero χ)))
  have hp := off false true Bool.false_ne_true
  have hq := off true false (Ne.symm Bool.false_ne_true)
  unfold entryOver at hp hq
  have es : (part z X false).hom x + (part z X true).hom x = x :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (slice_sum (z.asIso.hom.hom.app X))) x
  have ep : (part z X false).hom x - (part z X true).hom x = (z.asIso.hom.hom.app X).hom x :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (slice_parity (z.asIso.hom.hom.app X))) x
  have ds : φ.comp (part t X false).hom + φ.comp (part t X true).hom = φ := by
    rw [← LinearMap.comp_add]
    exact congrArg (fun f : G.obj X ⟶ G.obj X => φ.comp f.hom)
      (slice_sum (t.asIso.hom.hom.app X))
  have dp : φ.comp (part t X false).hom - φ.comp (part t X true).hom =
      φ.comp (t.asIso.hom.hom.app X).hom := by
    rw [← LinearMap.comp_sub]
    exact congrArg (fun f : G.obj X ⟶ G.obj X => φ.comp f.hom)
      (slice_parity (t.asIso.hom.hom.app X))
  conv_lhs => rw [← ep, ← ds]
  conv_rhs => rw [← dp, ← es]
  simp only [sub_eq_add_neg,mixedCoeff_add,mixedCoeff_neg,map_add,map_neg,hp,hq,neg_zero,
    add_zero,zero_add]

theorem compareOver_even (X : C) :
    (ModuleCat.extendScalars (leftField F G χ)).map (z.asIso.hom.hom.app X) ≫
      (compareOver F G χ).app X =
    (compareOver F G χ).app X ≫
      (ModuleCat.extendScalars (rightField F G χ)).map (t.asIso.hom.hom.app X) := by
  let σ := leftField F G χ
  let τ := rightField F G χ
  apply vector_ext σ (F.obj X)
  intro x
  apply form_ext τ (G.obj X)
  intro φ
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  erw [map_vector σ _ _ (z.asIso.hom.hom.app X) x,compareAt_eval,
    character_even_over χ hF hG]
  exact (compareAt_eval F G χ X x (φ.comp (t.asIso.hom.hom.app X).hom)).symm.trans
    (LinearMap.congr_fun (form_map τ _ _ (t.asIso.hom.hom.app X) φ).symm _)

theorem exists_evenIso_over [RightRigidCategory C] :
    ∃ e : F ⋙ ModuleCat.extendScalars (leftField F G χ) ≅
      G ⋙ ModuleCat.extendScalars (rightField F G χ), e.hom.IsMonoidal ∧ ∀ X,
      (ModuleCat.extendScalars (leftField F G χ)).map (z.asIso.hom.hom.app X) ≫ e.hom.app X =
      e.hom.app X ≫ (ModuleCat.extendScalars (rightField F G χ)).map (t.asIso.hom.hom.app X) := by
  let := isIso_of_monoidal (compareOver F G χ)
  exact ⟨asIso (compareOver F G χ),compareOver_monoidal F G χ,compareOver_even χ hF hG⟩

end CatLib.MatrixCoefficient.Mixed
