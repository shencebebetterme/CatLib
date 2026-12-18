/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:20:18 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Recognition
public import CatLib.TensorCategory.Module.Indecomposable

/-! # Exactness on a change of module category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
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

theorem TransitiveAction.indecomposable (k : Type l) [Field k] [IsAlgClosed k] {B N : Type*}
    [Category.{v} B] [Category.{v} N] [FiniteTensorCategory k B]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k] (tr : TransitiveAction B N) :
    IsIndecomposableModuleCategory k B N := by
  apply indecomposable_of_translate_hom
  intro X Y hx hy
  obtain ⟨U,p,ep⟩ := (generator_iff_composition_factors k (ModuleWeight.exact k tr) X).mpr
    (fun j => tr _ hx j.rep) Y
  refine ⟨U,p,fun z => hy ((IsZero.iff_id_eq_zero _).mpr ?_)⟩
  apply (cancel_epi p).mp
  rw [Category.comp_id,comp_zero,z]

namespace RelativeSequence
variable {L W : Type*} [Category.{v} L] [Category.{v} W]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    {V : DeligneTensorProduct.{v,max (v+1) l} k L M W}

/-- Evaluation at l of the C-module action, tensored with M. Only its
compatibility with the B-action and its values on pairs enter the proof. -/
def BaseChange (B : Type*) [Category.{v} B] [MonoidalCategory B]
    [MonoidalLeftAction B N] [MonoidalLeftAction B W]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
    (V : DeligneTensorProduct.{v,max (v+1) l} k L M W) : Prop :=
  ∀ l : L, ∃ R : N ⥤ W, PreservesFiniteColimits R ∧
    (∀ X : B, ∀ n, Nonempty (R.obj (X ⊙ₗ n) ≅ X ⊙ₗ R.obj n)) ∧
    ∀ Z m, Nonempty (R.obj (T.tensor.obj.obj (Z,m)) ≅ V.tensor.obj.obj (Z ⊙ₗ l,m))

omit [FiniteAbelianCategory k N] in
/-- Etingof–Gelaki, Theorem 2.9(i), for any exact indecomposable C-module. -/
theorem BaseChange.transitive (h : BaseChange B T V) (dom : Surjective B T)
    (ta : TransitiveAction A M) (tc : TransitiveAction C L) : TransitiveAction B W := by
  intro X hx Y
  obtain ⟨z,p,ep⟩ := (LocallyFinite.finite_length (k := k) X).exists_epi_simple hx
  obtain ⟨⟨l,m⟩,rfl⟩ := V.exteriorSimpleEquiv.surjective z
  obtain ⟨⟨t,n⟩,q,eq⟩ := V.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) Y)
  obtain ⟨Z,a,ea⟩ := (generator_iff_composition_factors k (ModuleWeight.exact k tc) l.rep).mpr
    (fun j => tc _ (Simple.not_isZero _) j.rep) t
  obtain ⟨U,b,eb⟩ := slice_epi dom ta (Simple.not_isZero m.rep) Z n
  obtain ⟨R,_,comm,pair⟩ := h l.rep
  let S := Prod.sectL L n ⋙ V.tensor.obj
  let : PreservesFiniteColimits S := (V.tensor.property.1 n).1
  let u : R.obj ((slice T).obj m.rep) ≅ V.tensor.obj.obj (l.rep,m.rep) :=
    (pair (𝟙_ C) m.rep).some ≪≫ (Prod.sectL L m.rep ⋙ V.tensor.obj).mapIso (λₗ[C] l.rep)
  let := (actionLeft_exact (M := W) U).2
  let f := (actionLeft W U).map (p ≫ (V.exteriorSimpleRepIso (l,m)).hom ≫ u.inv)
  exact ⟨U,_,𝟙 _,f ≫ (comm U _).some.inv ≫ R.map b ≫ (pair _ n).some.hom ≫ S.map a ≫ q,
    inferInstance,by unfold f; infer_instance⟩

omit [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [LinearModuleCategory A M k] in
/-- Joint generation from each simple in the slice implies transitivity. -/
theorem Extends.transitive_of_dominant (e : Extends i T)
    (gen : ∀ m : SimpleClass M, IsDominant (actionRight B ((slice T).obj m.rep))) :
    TransitiveAction B N := by
  intro X hx W
  obtain ⟨z,p,ep⟩ := (LocallyFinite.finite_length (k := k) X).exists_epi_simple hx
  obtain ⟨⟨y,m⟩,rfl⟩ := T.exteriorSimpleEquiv.surjective z
  obtain ⟨⟨Z,n⟩,q,eq⟩ := T.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) W)
  let Y := y.rep
  obtain ⟨R,a,l,c,comm,t⟩ := e.translate Y
  obtain ⟨U,S,j,b,mj,eb⟩ := gen m (T.tensor.obj.obj (Z ⊗ (Yᘁ : C),n))
  let L := Prod.sectL C n ⋙ T.tensor.obj
  let : PreservesFiniteColimits L := (T.tensor.property.1 n).1
  let := RingCategory.simpleUnit (C := C) k
  let := (coevaluation_mono_evaluation_epi Y (Yᘁ) (id_nonzero y.rep)).2
  let d : (Z ⊗ (Yᘁ : C)) ⊗ Y ⟶ Z :=
    (α_ Z (Yᘁ : C) Y).hom ≫ Z ◁ ε_ Y (Yᘁ) ≫ (ρ_ Z).hom
  have : Epi (Z ◁ ε_ Y (Yᘁ)) := (tensorLeft Z).map_epi _
  have : Epi d := by unfold d; infer_instance
  let u : R.obj ((slice T).obj m.rep) ≅ T.tensor.obj.obj (Y,m.rep) :=
    (t (𝟙_ C) m.rep).some ≪≫ (Prod.sectL C m.rep ⋙ T.tensor.obj).mapIso (λ_ Y)
  let := (actionLeft_exact (M := N) U).2
  let g := (actionLeft N U).map (p ≫ (T.exteriorSimpleRepIso (y,m)).hom ≫ u.inv)
  refine ⟨U, IsSubquotientOf.trans (Y := R.obj (U ⊙ₗ (slice T).obj m.rep))
    ⟨_,R.map j,R.map b ≫ (t _ n).some.hom ≫ L.map d ≫ q,inferInstance,inferInstance⟩ ?_⟩
  exact ⟨_,𝟙 _,g ≫ (comm U _).some.inv,inferInstance,by unfold g; infer_instance⟩

end RelativeSequence
end CatLib
