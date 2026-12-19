/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:04:29 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.DualTranslations
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import CatLib.TensorCategory.RightExactTensorFunctor

/-! # The tensor embedding from the original translations -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] (c : DualModel k C C D)

/-- The underlying object of a translation in the regular dual. -/
def DualModel.base : D ≌ C :=
  c.equiv.trans ((ModuleFunctor.regularDualEquivalence k C).symm.trans (unmopEquiv C))

theorem DualModel.base_linear : c.base.functor.Linear k := by
  let := c.linear
  let := c.additive
  let f := (ModuleFunctor.regularExactAction k C).asEquivalence
  let : f.functor.Linear k := by
    constructor
    intro X Y g r
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext Z
    change Z ◁ (r • g) = r • (Z ◁ g)
    simp
  let : f.inverse.Linear k := CategoryTheory.Equivalence.inverseLinear k f
  exact inferInstanceAs ((c.equiv.functor ⋙ unmopFunctor _ ⋙ f.inverse).Linear k)

def DualModel.baseIso (X : D) (x : C) :
    x ⊗ c.base.functor.obj X ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x :=
  ((unmopFunctor _ ⋙ (rightExactModuleFunctor C C C k).ι ⋙
    ModuleFunctor.forget ⋙ (CategoryTheory.evaluation C C).obj x).mapIso
      ((ModuleFunctor.regularDualEquivalence k C).counitIso.app (c.equiv.functor.obj X)))

variable {B M N E : Type*} [Category.{v} B] [Category.{v} E] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k B] [FiniteTensorCategory k E]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (b : DualModel k B N E)
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
    (P : C ⥤ ModuleFunctor B N N) [P.Monoidal]

omit [FiniteAbelianCategory k N] in
theorem translates_exact (X : C) :
    rightExactModuleFunctor B N N k (P.obj X) := by
  let := actionOfMonoidalFunctorToEndofunctorMop (reversedFunctor (P ⋙ ModuleFunctor.forget))
  exact ⟨(actionLeft_exact (M := N) (mop X)).2,ModuleFunctor.linearOfAction k (P.obj X)⟩

variable (k) in
def liftTranslations : C ⥤ RightExactModuleFunctor B N N k :=
  (rightExactModuleFunctor B N N k).lift P (translates_exact P)

instance : (liftTranslations (k := k) P).Monoidal :=
  monoidalLift (rightExactModuleFunctor B N N k) P (translates_exact P)

omit [FiniteAbelianCategory k N] [MonoidalLeftAction B N] [LinearModuleCategory B N k] in
/-- A tensor comparison can be tested by a single faithful exact
evaluation against a linear right exact functor. -/
theorem tensor_of_exact_evaluation (j : D ⥤ E) [j.Monoidal]
    (F : E ⥤ N) [F.Faithful] [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F]
    (H : D ⥤ N) [H.Linear k] [PreservesFiniteColimits H]
    (u : j ⋙ F ≅ H) : ∃ _ : j.Additive, IsTensorFunctor k j := by
  let := RingCategory.simpleUnit (C := D) k
  let := RingCategory.simpleUnit (C := E) k
  let : H.Additive := rightExactFunctor_le_additiveFunctor _ _ H (inferInstanceAs (PreservesFiniteColimits H))
  let := Functor.additive_of_iso u.symm
  let : (j ⋙ F).Linear k := Functor.linear_of_iso k u.symm
  let : PreservesFiniteColimits (j ⋙ F) := preservesFiniteColimits_of_natIso u.symm
  let : F.ReflectsIsomorphisms := ⟨fun f _ => by
    have : Mono f := F.mono_of_mono_map inferInstance
    have : Epi f := F.epi_of_epi_map inferInstance
    exact isIso_of_mono_of_epi f⟩
  let := preservesFiniteColimits_of_reflects_of_preserves j F
  let := Functor.additive_of_comp_faithful j F
  let : j.Linear k := by
    constructor
    intro X Y f a
    apply F.map_injective
    rw [F.map_smul]
    exact (j ⋙ F).map_smul a f
  exact ⟨inferInstance,isTensorFunctor_of_rightExactMonoidal k j (Simple.not_isZero _)⟩

omit [FiniteAbelianCategory k N] [MonoidalLeftAction B N] [LinearModuleCategory B N k] in
/-- A tensor comparison can be tested by a single faithful exact
evaluation against a fully faithful right exact functor. -/
theorem tensor_of_evaluation (j : D ⥤ E) [j.Monoidal]
    (F : E ⥤ N) [F.Faithful] [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F]
    (H : D ⥤ N) [H.Full] [H.Linear k] [PreservesFiniteColimits H]
    (u : j ⋙ F ≅ H) : ∃ _ : j.Additive, IsTensorFunctor k j ∧ j.Full := by
  obtain ⟨a,t⟩ := tensor_of_exact_evaluation (k := k) j F H u
  let := Functor.Full.of_iso u.symm
  exact ⟨a,t,Functor.Full.of_comp_faithful j F⟩

omit [P.Monoidal] in
/-- Detect a specified translation factor by its evaluation on a simple slice. -/
theorem tensor_of_translation [IsAlgClosed k] (e : IsExactModuleAction B N)
    {m : M} [Simple m]
    (j : D ⥤ E) [j.Monoidal]
    (u : P ⋙ ModuleFunctor.forget ⋙ (CategoryTheory.evaluation N N).obj ((slice T).obj m) ≅
      Prod.sectL C m ⋙ T.tensor.obj)
    (z : j ⋙ b.equiv.functor ⋙ unmopFunctor _ ⋙ (rightExactModuleFunctor B N N k).ι ≅
      c.base.functor ⋙ P) :
    ∃ _ : j.Additive, IsTensorFunctor k j ∧ j.Full := by
  let := b.monoidal
  let := b.linear
  let := b.additive
  let := finiteMultitensorOfExact k e
  let := DualModuleCategory.linearModuleCategory k e
  let := RestrictAction.action b.equiv.functor N
  let := RestrictAction.linear b.equiv.functor (M := N) k
  let := RingCategory.simpleUnit (C := E) k
  let w := (slice T).obj m
  let F := actionRight E w
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let : F.Faithful := faithful_of_detects_zero F
    (actionRight_detects_zero (C := E) w (slice_nonzero (Simple.not_isZero _)))
  let H := Prod.sectL C m ⋙ T.tensor.obj
  let : H.Full := (exterior_embedding T m).full
  let : H.Linear k := (T.tensor.property.1 m).2
  let : PreservesFiniteColimits H := (T.tensor.property.1 m).1
  let := c.base_linear
  let v : j ⋙ F ≅ c.base.functor ⋙ H :=
    Functor.isoWhiskerRight z (ModuleFunctor.forget ⋙ (CategoryTheory.evaluation N N).obj w) ≪≫
      Functor.isoWhiskerLeft c.base.functor u
  exact tensor_of_evaluation (k := k) j F (c.base.functor ⋙ H) v

include b c in
/-- The original right translations give the first embedding into the
dual category. One simple m suffices to detect fullness and exactness. -/
theorem translation_embedding [IsAlgClosed k] (e : IsExactModuleAction B N)
    {m : M} [Simple m]
    (u : P ⋙ ModuleFunctor.forget ⋙ (CategoryTheory.evaluation N N).obj ((slice T).obj m) ≅
      Prod.sectL C m ⋙ T.tensor.obj) :
    ∃ (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full),
      ∀ X : D, Nonempty ((b.equiv.functor.obj (j.obj X)).unmop.obj ≅
        P.obj (c.base.functor.obj X)) := by
  let := c.monoidal
  let := b.monoidal
  let M' := ModuleFunctor.regularDualEquivalence k C
  let : M'.functor.Monoidal := inferInstanceAs (ModuleFunctor.regularDualEquivalence k C).functor.Monoidal
  let : M'.inverse.Monoidal := M'.inverseMonoidal
  let : b.equiv.inverse.Monoidal := b.equiv.inverseMonoidal
  let L := c.equiv.functor ⋙ M'.inverse ⋙ reversedFunctor (liftTranslations k P)
  let j := L ⋙ b.equiv.inverse
  let V := unmopFunctor _ ⋙ (rightExactModuleFunctor B N N k).ι
  let z := Functor.isoWhiskerRight (Functor.isoWhiskerLeft L b.equiv.counitIso) V
  obtain ⟨add,tens,ff⟩ := tensor_of_translation c b P e j u z
  exact ⟨j,inferInstance,add,tens,ff,fun X => ⟨z.app X⟩⟩

end CatLib.RelativeSequence
