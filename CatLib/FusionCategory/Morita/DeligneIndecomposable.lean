/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:05:29 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneProduct.Solvable.Fusion
public import CatLib.CategoryTheory.Semisimple.DeligneUniversal
public import CatLib.TensorCategory.Module.BlockMoritaIdeals
public import CatLib.TensorCategory.Module.MultifusionSandwichFunctor

/-! # Indecomposable multifusion categories and Deligne products

A nonzero tensor ideal contains a simple exterior product. Restrict the
ideal first to one slice and then the other to show that it contains
the unit. The two slices need not be monoidal functors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Limits Functor.Monoidal
open TensorCategory
open scoped CategoryTheory.Prod CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

universe v
variable {k : Type*} [Field k] {C D E : Type*}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]

/-- An indecomposable multitensor category remains indecomposable when
the tensor order is reversed. -/
theorem IsIndecomposableMultitensorCategory.reverse (hc : IsIndecomposableMultitensorCategory C) :
    letI := MultifusionCategory.reverseTensor k C
    IsIndecomposableMultitensorCategory Cᴹᵒᵖ := by
  let := MultifusionCategory.reverseTensor k C
  let : (mopFunctor C).IsEquivalence := inferInstanceAs (mopEquiv C).functor.IsEquivalence
  intro S T hs ht disj _
  let := hs.toIsSerreClass
  have h : IsSerreTensorIdeal (S.inverseImage (mopFunctor C)) := {
    toIsSerreClass := inferInstance
    tensor_left := fun A X => hs.tensor_right (mop X) (mop A)
    tensor_right := fun X A => hs.tensor_left (mop A) (mop X) }
  rcases h.zero_or_all k hc with h | h
  · exact Or.inl fun X x => (mopFunctor C).map_isZero (h X.unmop x)
  · exact Or.inr fun X x => disj X (h X.unmop) x

namespace TensorCategory.IsDeligneProduct
variable {J : C × D ⥤ E} [J.Monoidal] (h : IsDeligneProduct k J)
    {S : ObjectProperty E} (hs : IsSerreTensorIdeal S)

include h hs in
theorem ideal_left (Y : D) : IsSerreTensorIdeal (S.inverseImage (Prod.sectL C Y ⋙ J)) := by
  let := hs.toIsSerreClass
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let (Y : D) : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let F := Prod.sectL C Y ⋙ J
  let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (h.rightExactBilinear.1 Y).1
  let := (exact_of_all_projective F).1
  let := (exact_of_all_projective F).2
  refine { toIsSerreClass := inferInstance, tensor_left := ?_, tensor_right := ?_ }
  · intro A X hx
    exact S.prop_of_iso (μIso J (A, 𝟙_ D) (X, Y) ≪≫ J.mapIso ((Iso.refl _).prod (λ_ Y)))
      (hs.tensor_left (J.obj (A, 𝟙_ D)) (J.obj (X,Y)) hx)
  · intro X A hx
    exact S.prop_of_iso (μIso J (X, Y) (A, 𝟙_ D) ≪≫ J.mapIso ((Iso.refl _).prod (ρ_ Y)))
      (hs.tensor_right (J.obj (X,Y)) (J.obj (A, 𝟙_ D)) hx)

include h hs in
theorem ideal_right (X : C) : IsSerreTensorIdeal (S.inverseImage (Prod.sectR X D ⋙ J)) := by
  let := hs.toIsSerreClass
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let (Y : D) : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let F := Prod.sectR X D ⋙ J
  let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (h.rightExactBilinear.2 X).1
  let := (exact_of_all_projective F).1
  let := (exact_of_all_projective F).2
  refine { toIsSerreClass := inferInstance, tensor_left := ?_, tensor_right := ?_ }
  · intro A Y hy
    exact S.prop_of_iso (μIso J (𝟙_ C, A) (X, Y) ≪≫ J.mapIso ((λ_ X).prod (Iso.refl _)))
      (hs.tensor_left (J.obj (𝟙_ C, A)) (J.obj (X,Y)) hy)
  · intro Y A hy
    exact S.prop_of_iso (μIso J (X, Y) (𝟙_ C, A) ≪≫ J.mapIso ((ρ_ X).prod (Iso.refl _)))
      (hs.tensor_right (J.obj (X,Y)) (J.obj (𝟙_ C, A)) hy)

include h in
/-- A Deligne product of indecomposable multifusion categories is indecomposable. -/
theorem indecomposable [IsAlgClosed k] (hc : IsIndecomposableMultitensorCategory C)
    (hd : IsIndecomposableMultitensorCategory D) : IsIndecomposableMultitensorCategory E := by
  let := AdmitsMultifusion.ofExisting k C
  let := AdmitsMultifusion.ofExisting k D
  intro S T hs ht disj _
  let := hs.toIsSerreClass
  by_cases z : ∀ Z, S Z → IsZero Z
  · exact Or.inl z
  push Not at z
  obtain ⟨Z, hZ, nz⟩ := z
  obtain ⟨X,Y,i,r,s,t,hr⟩ := h.exists_simple_retract (Z := Z) (fun e => nz ((IsZero.iff_id_eq_zero Z).mpr e))
  let m : IsSplitMono i := ⟨⟨r, hr⟩⟩
  have hx := S.prop_of_mono i hZ
  have hx' := ((h.ideal_left hs Y).zero_or_all k hc).resolve_left
    (fun all => Simple.not_isZero X (all X hx)) (𝟙_ C)
  have hy := ((h.ideal_right hs (𝟙_ C)).zero_or_all k hd).resolve_left
    (fun all => Simple.not_isZero Y (all Y hx')) (𝟙_ D)
  have one : S (𝟙_ E) := S.prop_of_iso (εIso J).symm hy
  exact Or.inr fun V v => disj V (S.prop_of_iso (λ_ V) (hs.tensor_right _ V one)) v

end TensorCategory.IsDeligneProduct
end CatLib
