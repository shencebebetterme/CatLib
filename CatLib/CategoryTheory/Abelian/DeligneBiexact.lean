/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:16:35 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneSimple
public import CatLib.CategoryTheory.Abelian.ExactOnSimpleQuotients
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Biexact bifunctors and the Deligne product (EGNO 1.11.2(v))

Test exactness on epimorphisms onto simples. Refine each to an exterior
epimorphism and factor it into two maps, one for each variable. Biexactness
then tests the two kernels individually. No projectives in the factors or
in the Deligne product are required.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory CategoryTheory.Functor Limits ExactOnSimpleQuotients
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

universe u v w t l

/-- For an exact slice `F`, exactness of `F ⋙ H` tests the kernel of `F.map p`. -/
private theorem mono_map_kernel_slice {C E A : Type*} [Category* C] [Category* E] [Category* A]
    [Abelian C] [Abelian E] (F : C ⥤ E) [F.Additive] [PreservesFiniteLimits F]
    (H : E ⥤ A) [PreservesFiniteLimits (F ⋙ H)] {X Y : C} (p : X ⟶ Y) :
    Mono (H.map (kernel.ι (F.map p))) := by
  have h : Mono (H.map (F.map (kernel.ι p))) := inferInstanceAs (Mono ((F ⋙ H).map (kernel.ι p)))
  have eq : inv (kernelComparison p F) ≫ F.map (kernel.ι p) = kernel.ι (F.map p) := by
    rw [← kernelComparison_comp_ι, IsIso.inv_hom_id_assoc]
  rw [← eq, Functor.map_comp]
  infer_instance

variable {k : Type l} [Field k]
    {C : Type u} {D : Type w} {E : Type t} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)
    [LocallyFinite k C] [LocallyFinite k D] [LocallyFinite k E]

local notation "J" => T.tensor.obj

/-- Exactness of a right exact functor out of a locally finite Deligne
product is detected on the exterior slices when one factor is split. -/
theorem preservesFiniteLimits_of_biexact (c : IsSplit k C)
    {A : Type*} [Category* A] [Abelian A] (H : E ⥤ A) [H.Additive] [PreservesFiniteColimits H]
    (left : ∀ Y : D, PreservesFiniteLimits (Prod.sectL C Y ⋙ J ⋙ H))
    (right : ∀ X : C, PreservesFiniteLimits (Prod.sectR X D ⋙ J ⋙ H)) :
    PreservesFiniteLimits H := by
  apply ExactOnSimpleQuotients.preservesFiniteLimits H (LocallyFinite.finite_length (k := k))
  intro Z simple W e epi
  obtain ⟨X,Y,sX,sY,⟨i⟩⟩ := T.exists_iso_simple_pair c Z
  have ne : e ≫ i.inv ≠ 0 := by
    intro he
    apply id_nonzero Z
    apply (cancel_epi e).mp
    rw [Category.comp_id, comp_zero, ← Category.comp_id e, ← i.inv_hom_id,
      ← Category.assoc, he, zero_comp]
  obtain ⟨P,Q,x,y,a,ex,ey,ha⟩ := T.exists_epi_pair_factor c (e ≫ i.inv) ne
  let F := Prod.sectL C Q ⋙ J
  let G := Prod.sectR X D ⋙ J
  let : F.Additive := T.tensor.additiveLeft Q
  let : G.Additive := T.tensor.additiveRight X
  let : PreservesFiniteColimits F := (T.tensor.property.1 Q).1
  let : PreservesFiniteColimits G := (T.tensor.property.2 X).1
  let : PreservesFiniteLimits F := T.exterior_biexact.1 Q
  let : PreservesFiniteLimits G := T.exterior_biexact.2 X
  let : PreservesFiniteLimits (F ⋙ H) := left Q
  let : PreservesFiniteLimits (G ⋙ H) := right X
  let p := F.map x
  let q := G.map y
  have hm : Mono (H.map (kernel.ι (p ≫ q))) :=
    mono_map_kernel_comp H p q (mono_map_kernel_slice F H x) (mono_map_kernel_slice G H y)
  refine mono_map_kernel_of_factorization H ((p ≫ q) ≫ i.hom)
    (mono_map_kernel_postcomp H _ _ hm) e a ?_
  rw [show p ≫ q = (J).map (x ×ₘ y) from (T.map_pair_eq x y).symm, ← ha]
  simp

attribute [local instance] Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts

/-- EGNO 1.11.2(v), assuming only that the first locally finite factor
is split. The chosen lift is right exact by construction. -/
theorem lift_preservesFiniteLimits (c : IsSplit k C)
    {A : Type (max (v+1) l)} [Category.{v} A] [Abelian A] [Linear k A]
    (F : RightExactBilinearFunctor k C D A)
    (left : ∀ Y : D, PreservesFiniteLimits (Prod.sectL C Y ⋙ F.obj))
    (right : ∀ X : C, PreservesFiniteLimits (Prod.sectR X D ⋙ F.obj)) :
    PreservesFiniteLimits (T.lift F).obj := by
  let : PreservesFiniteColimits (T.lift F).obj := (T.lift F).property.1
  let : (T.lift F).obj.Additive := Functor.additive_of_preservesBinaryBiproducts _
  apply T.preservesFiniteLimits_of_biexact c
  · intro Y
    have := left Y
    exact preservesFiniteLimits_of_natIso (isoWhiskerLeft (Prod.sectL C Y) (T.liftIso F).symm)
  · intro X
    have := right X
    exact preservesFiniteLimits_of_natIso (isoWhiskerLeft (Prod.sectR X D) (T.liftIso F).symm)

/-- EGNO 1.11.2(v) over the book's algebraically closed field.
The lift of any separately exact bilinear bifunctor is exact. -/
theorem lift_exact [IsAlgClosed k]
    {A : Type (max (v+1) l)} [Category.{v} A] [Abelian A] [Linear k A]
    (F : RightExactBilinearFunctor k C D A)
    (left : ∀ Y : D, PreservesFiniteLimits (Prod.sectL C Y ⋙ F.obj))
    (right : ∀ X : C, PreservesFiniteLimits (Prod.sectR X D ⋙ F.obj)) :
    PreservesFiniteLimits (T.lift F).obj ∧ PreservesFiniteColimits (T.lift F).obj :=
  ⟨T.lift_preservesFiniteLimits (split_of_isAlgClosed C k) F left right, (T.lift F).property.1⟩

end CatLib.DeligneTensorProduct
