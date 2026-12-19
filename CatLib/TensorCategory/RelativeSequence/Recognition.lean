/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:13:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeSeparator
public import CatLib.TensorCategory.RelativeSequence.Surjectivity

/-! # Relative exactness characterized by induction -/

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
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
open scoped MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear Functor.LeftLinear
variable (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)

/-- Exactness with respect to M in the quotient formulation. -/
def IsExact : Prop := Surjective B T ∧ Normal B T ∧ ∀ X, i.essImage X ↔ kernel B T X

/-- Faithful restriction for vector-space valued functors tests joint generation. -/
def Separates : Prop :=
  letI := RestrictAction.right i B
  (relativeDeligneRestriction (ModuleCat.{v} k) k (pairing i T lin)).Faithful

omit [i.Additive] [IsTensorFunctor k i] in
theorem transitive_of_detection (e : Extends i T) (ta : TransitiveAction A M)
    (detect : letI := RestrictAction.right i B
      ∀ {X Y : N} (f : X ⟶ Y), (∀ m n, ∀ g : (pairing i T lin).obj.toFunctor.obj (m,n) ⟶ X,
        g ≫ f = 0) → f = 0) : TransitiveAction B N := by
  let := RestrictAction.right i B
  obtain ⟨P,_,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := B) k
  have gp : GeneratesByFiniteSums P := fun X => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k P X sep⟩
  apply e.transitive_of_slice
  intro m hm Z n
  let F := actionRight B ((slice T).obj m)
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  have gen := (generator_iff_composition_factors k (ModuleWeight.exact k ta) m).mpr
    (fun j => ta m hm j.rep)
  have s : IsSeparator (F.obj P) := by
    apply (Preadditive.isSeparator_iff _).mpr
    intro X Y f h
    apply detect
    intro U t g
    obtain ⟨L,p,ep⟩ := gen t
    let : PreservesFiniteColimits (slice T) := (T.tensor.property.2 (𝟙_ C)).1
    let := (actionLeft_exact (M := N) U).2
    let q : F.obj (U ⊗ i.obj L) ⟶ (pairing i T lin).obj.toFunctor.obj (U,t) :=
      (αₗ U (i.obj L) ((slice T).obj m)).hom ≫
        (actionLeft N U).map ((lineator i T lin L m).hom ≫ (slice T).map p)
    have : Epi q := by unfold q; infer_instance
    apply (cancel_epi q).mp
    apply TensorPresentation.hom_ext_of_generates P F gp (X := U ⊗ i.obj L)
    intro b
    rw [comp_zero,comp_zero,← Category.assoc,← Category.assoc,h]
  let W := T.tensor.obj.obj (Z,n)
  let b := Module.finBasis k (F.obj P ⟶ W)
  let V := fun _ : Fin (Module.finrank k (F.obj P ⟶ W)) => P
  let d : (⨁ F.obj ∘ V) ⟶ W := biproduct.desc b
  let : Epi d := FiniteRightAdjoint.epi_basisDesc k _ W s
  exact ⟨⨁ V,(F.mapBiproduct V).hom ≫ d,epi_comp _ d⟩

omit [i.Additive] [IsTensorFunctor k i] in
theorem transitive_of_separates (e : Extends i T) (ta : TransitiveAction A M)
    (faith : Separates i T lin) : TransitiveAction B N := by
  let := RestrictAction.right i B
  exact transitive_of_detection i T lin e ta
    (fun f => zero_of_pure_tensors (pairing i T lin) faith f)

/-- Etingof–Gelaki, Theorem 3.6(i)–(ii). Three target tests suffice,
with no prior dominance or exactness of the B-module assumed. -/
theorem exact_iff [i.Full] (e : Extends i T) (ex : IsExactModuleAction A M)
    (ind : IsIndecomposableModuleCategory k A M) (nz : ∃ m : M, ¬ IsZero m) :
    IsExact i T ↔ Universal i T lin ∧ Separates i T lin := by
  let := RestrictAction.right i B
  have ta := ind.transitive k ex
  constructor
  · rintro ⟨dom,h⟩
    have c := (e.normal_iff nz).mp h
    let R := induction i T lin c (e.transitive dom ta) nz
    exact ⟨(universal_iff i T lin e dom ex ind nz).mpr h,(R.universal (ModuleCat.{v} k)).faithful⟩
  · rintro ⟨uv,s⟩
    have tr := transitive_of_separates i T lin e ta s
    exact ⟨surjective i T lin ta tr nz,(e.normal_iff nz).mpr (closed_of_universal i T lin ex uv)⟩

end RelativeSequence
end CatLib
