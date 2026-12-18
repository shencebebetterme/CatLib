/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:43:32 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Dimension
public import CatLib.CategoryTheory.Abelian.DelignePresentation
public import CatLib.CategoryTheory.Abelian.RightExactFunctorSums

/-! # Dominance of the action functor and transitivity on C ⊠ M -/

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

/-- The action functor B → Rex(M,C ⊠ M) from (5). -/
def action (B : Type*) [Category.{v} B] [FiniteTensorCategory k B] [MonoidalLeftAction B N]
    [LinearModuleCategory B N k] (T : DeligneTensorProduct.{v,max (v+1) l} k C M N) :
    B ⥤ RightExactLinearFunctor k M N :=
  (rightExactLinear k M N).lift
    (curriedAction B N ⋙ (Functor.whiskeringLeft M N N).obj (slice T))
    (fun X => rightExactLinear_comp k N (T.tensor.property.2 (𝟙_ C))
      (G := actionLeft N X) ⟨(actionLeft_exact X).2,LinearModuleCategory.linear_left X⟩)

/-- Dominance in its quotient formulation. -/
def Surjective (B : Type*) [Category.{v} B] [FiniteTensorCategory k B] [MonoidalLeftAction B N]
    [LinearModuleCategory B N k] (T : DeligneTensorProduct.{v,max (v+1) l} k C M N) : Prop :=
  ∀ Y, ∃ X, ∃ p : (action B T).obj X ⟶ Y, Epi p

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
theorem surjective_iff [EnoughProjectives (RightExactLinearFunctor k M N)]
    (fr : ∀ Y : RightExactLinearFunctor k M N, Projective Y → Injective Y) :
    Surjective B T ↔ IsDominant (action B T) := by
  refine ⟨fun h Y => ?_,fun d Y => ?_⟩
  · obtain ⟨X,p,ep⟩ := h Y
    exact ⟨X,_,𝟙 _,p,inferInstance,ep⟩
  · obtain ⟨X,S,j,p,mj,ep⟩ := d (Projective.over Y)
    let := fr (Projective.over Y) inferInstance
    let l := Injective.factorThru p j
    have : Epi l := epi_of_epi_fac (Injective.comp_factorThru p j)
    exact ⟨X,l ≫ Projective.π Y,inferInstance⟩

variable (e : Extends i T) (dom : Surjective B T) (ta : TransitiveAction A M)

omit [FiniteAbelianCategory k N] in
include dom ta in
theorem slice_epi {m : M} (hm : ¬ IsZero m) (Z : C) (n : M) :
    ∃ (X : B) (p : X ⊙ₗ (slice T).obj m ⟶ T.tensor.obj.obj (Z,n)), Epi p := by
  have ex := ModuleWeight.exact k ta
  obtain ⟨U,f,ef⟩ := (ModuleInternalHom.generator_iff_composition_factors k ex m).mpr
    (fun j => ta m hm j.rep) n
  let R := Prod.sectR Z M ⋙ T.tensor.obj
  let : PreservesFiniteColimits R := (T.tensor.property.2 Z).1
  let G : RightExactLinearFunctor k M N :=
    ⟨actionLeft M U ⋙ R,rightExactLinear_comp k N
      ⟨(actionLeft_exact U).2,LinearModuleCategory.linear_left U⟩ (T.tensor.property.2 Z)⟩
  obtain ⟨X,p,ep⟩ := dom G
  let F := (rightExactLinear k M N).ι ⋙ (evaluation M N).obj m
  have : Epi (F.map p) := F.map_epi p
  exact ⟨X,F.map p ≫ R.map f,epi_comp _ _⟩

variable (cover : ∀ {m : M}, ¬ IsZero m → ∀ (Z : C) (n : M),
    ∃ (X : B) (p : X ⊙ₗ (slice T).obj m ⟶ T.tensor.obj.obj (Z,n)), Epi p)

omit [IsAlgClosed k] [LinearModuleCategory A M k] [LinearModuleCategory B N k]
  [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] [i.Additive] [i.Monoidal] [IsTensorFunctor k i] in
include e cover in
theorem Extends.exterior_epi {m : M} (hm : ¬ IsZero m) (Y : C) (hy : ¬ IsZero Y)
    (Z : C) (n : M) :
    ∃ (X : B) (p : X ⊙ₗ T.tensor.obj.obj (Y,m) ⟶ T.tensor.obj.obj (Z,n)), Epi p := by
  obtain ⟨R,a,l,c,comm,t⟩ := e.translate Y
  obtain ⟨X,f,ef⟩ := cover hm (Z ⊗ (Yᘁ : C)) n
  let L := Prod.sectL C n ⋙ T.tensor.obj
  let : PreservesFiniteColimits L := (T.tensor.property.1 n).1
  let := RingCategory.simpleUnit (C := C) k
  let := (coevaluation_mono_evaluation_epi Y (Yᘁ)
    (fun h => hy ((IsZero.iff_id_eq_zero Y).2 h))).2
  let p : (Z ⊗ (Yᘁ : C)) ⊗ Y ⟶ Z :=
    (α_ Z (Yᘁ : C) Y).hom ≫ Z ◁ ε_ Y (Yᘁ) ≫ (ρ_ Z).hom
  have : Epi (Z ◁ ε_ Y (Yᘁ)) := (tensorLeft Z).map_epi _
  have : Epi p := by unfold p; infer_instance
  let u : R.obj ((slice T).obj m) ≅ T.tensor.obj.obj (Y,m) :=
    (t (𝟙_ C) m).some ≪≫ (Prod.sectL C m ⋙ T.tensor.obj).mapIso (λ_ Y)
  let v := (actionLeft N X).mapIso u.symm ≪≫ (comm X ((slice T).obj m)).some.symm
  exact ⟨X,v.hom ≫ R.map f ≫ (t _ n).some.hom ≫ L.map p,
    by infer_instance⟩

omit [LinearModuleCategory A M k] [i.Additive] [i.Monoidal] [IsTensorFunctor k i] in
include e cover in
theorem Extends.transitive_of_slice : TransitiveAction B N := by
  intro V hv W
  obtain ⟨z,p,ep⟩ := (LocallyFinite.finite_length (k := k) V).exists_epi_simple hv
  obtain ⟨⟨y,m⟩,rfl⟩ := T.exteriorSimpleEquiv.surjective z
  obtain ⟨⟨Z,n⟩,q,eq⟩ := T.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) W)
  obtain ⟨X,f,ef⟩ := e.exterior_epi cover (Simple.not_isZero m.rep) y.rep
    (Simple.not_isZero _) Z n
  let := (actionLeft_exact (M := N) X).2
  let g := (actionLeft N X).map (p ≫ (T.exteriorSimpleRepIso (y,m)).hom)
  exact ⟨X,_,𝟙 _,g ≫ f ≫ q,inferInstance,by unfold g; infer_instance⟩

omit [i.Additive] [i.Monoidal] [IsTensorFunctor k i] in
include e dom ta in
theorem Extends.transitive : TransitiveAction B N :=
  e.transitive_of_slice (slice_epi dom ta)

omit [i.Additive] [i.Monoidal] [IsTensorFunctor k i] in
include e dom ta in
theorem Extends.exactAction : IsExactModuleAction B N :=
  ModuleWeight.exact k (e.transitive dom ta)

include e dom in
/-- Etingof–Gelaki 3.4 in the action presentation (5). -/
theorem Extends.dimension_criterion [i.Full] (ex : IsExactModuleAction A M)
    (ind : IsIndecomposableModuleCategory k A M) (nz : ∃ m : M, ¬ IsZero m) :
    globalFPDim k A * globalFPDim k C ≤ globalFPDim k B ∧
      ((Normal B T ∧ ∀ X, i.essImage X ↔ kernel B T X) ↔
        globalFPDim k B = globalFPDim k A * globalFPDim k C) :=
  e.dimension (ind.transitive k ex) (e.transitive dom (ind.transitive k ex)) nz

end RelativeSequence
end CatLib
