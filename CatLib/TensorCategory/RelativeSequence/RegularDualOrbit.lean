/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:06:39 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.OrbitDimension
public import CatLib.TensorCategory.RelativeSequence.TranslationEmbedding
public import CatLib.TensorCategory.Factorization.Regular
public import CatLib.TensorCategory.RelativeSequence.RegularEvaluation

/-! # The regular dual orbit from the original translations -/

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
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
variable {D E Q U : Type*}
    [Category.{v} D] [Category.{v} E] [Category.{v} Q] [Category.{v} U]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E] [FiniteTensorCategory k Q]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    [MonoidalLeftAction D C]
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q C U)

/-- Right translations of the original sequence, compatible with
exterior multiplication by x as A-module functors. -/
def ExteriorTranslations (i : A ⥤ B) [i.Monoidal]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N) : Prop :=
  letI := RestrictAction.action i N
  ∃ (h : MixedRankOne.ExteriorAction A T) (P : C ⥤ ModuleFunctor B N N), Nonempty P.Monoidal ∧
    (∀ m, Nonempty (P ⋙ ModuleFunctor.forget ⋙ (CategoryTheory.evaluation N N).obj
      ((slice T).obj m) ≅ Prod.sectL C m ⋙ T.tensor.obj)) ∧
    ∀ x Y : C, Nonempty ((h.inclusion.obj x).obj.comp (RestrictAction.restrict i (P.obj Y)) ≅
      (h.inclusion.obj (x ⊗ Y)).obj)

theorem DualModel.regular_equivalence [LinearModuleCategory D C k] (c : DualModel k C C D)
    (ev : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x)) :
    (actionRight D (𝟙_ C)).IsEquivalence := by
  obtain ⟨_,_⟩ := c.regular ev
  refine { essSurj := ⟨fun x => ?_⟩ }
  let X := c.base.inverse.obj x
  exact ⟨X,⟨(ev X _).some ≪≫ (c.baseIso X _).symm ≪≫ λ_ _ ≪≫ c.base.counitIso.app x⟩⟩

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] [i.Additive]
    [IsTensorFunctor k i] [LinearModuleCategory A M k] [LinearModuleCategory B N k] in
theorem ExteriorTranslations.extends_action (tr : ExteriorTranslations i T) : Extends i T := by
  let := RestrictAction.action i N
  obtain ⟨act,P,mon,u,_⟩ := tr
  have t : Translations B T := ⟨P,mon,u⟩
  exact ⟨fun X m => ⟨Functor.LeftLinear.μₗIso (act.inclusion.obj (𝟙_ C)).obj.toFunctor X m⟩,
    t.translate T⟩

/-- Right translations on the original extension give the dual embedding
and restriction action already under transitivity. -/
theorem regular_dual_extension (tb : TransitiveAction B N)
    (ta : TransitiveAction A M) (m : ∃ x : M, ¬ IsZero x)
    (a : DualModel k A M Q) (b : DualModel k B N E) (c : DualModel k C C D)
    (ev : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x))
    (tr : ExteriorTranslations i T) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k)
      (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full),
      Extends j S ∧ Translations E S ∧ RestrictionModel i T S b.equiv := by
  have en := ModuleWeight.exact k tb
  obtain ⟨n,hn⟩ := m
  obtain ⟨s,_,_⟩ := (LocallyFinite.finite_length (k := k) n).exists_epi_simple hn
  let := RestrictAction.action i N
  obtain ⟨act,P,⟨mon⟩,u,w⟩ := tr
  obtain ⟨j,jm,ja,jt,jf,v⟩ := translation_embedding c b P en (u s.rep).some
  obtain ⟨eu,lu,res,t,z⟩ := dualTranslations_slice i b T S a (ModuleWeight.exact k ta) en act
  have ext : Extends j S := by
    refine ⟨?_,t.translate S⟩
    intro X x
    apply z
    let η := (RestrictAction.restriction i N N).mapIso (v X).some
    let δ := c.baseIso X x ≪≫ (ev X x).some.symm
    exact ⟨(ModuleFunctor.precompose (act.inclusion.obj x).obj N).mapIso η ≪≫
      (w x _).some ≪≫ (rightExactModuleFunctor A M N k).ι.mapIso (act.inclusion.mapIso δ)⟩
  exact ⟨eu,lu,j,jm,ja,jt,jf,ext,t,res⟩

variable [LinearModuleCategory D C k]

/-- At the regular module the orbit for the constructed dual action
is an equivalence. No dual arrow, slice lineator or dual translations
are required as inputs. -/
theorem regular_dual_orbit [i.Full] (h : IsExact i T)
    (ta : TransitiveAction A M) (m : ∃ x : M, ¬ IsZero x)
    (a : DualModel k A M Q) (b : DualModel k B N E) (c : DualModel k C C D)
    (ev : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x))
    (tr : ExteriorTranslations i T) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k)
      (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full),
      Extends j S ∧ Translations E S ∧
        (actionRight E ((slice S).obj (𝟙_ C))).IsEquivalence := by
  let := RingCategory.simpleUnit (C := C) k
  have e := tr.extends_action
  have tb := e.transitive h.1 ta
  have en := ModuleWeight.exact k tb
  obtain ⟨n,hn⟩ := m
  obtain ⟨eu,lu,j,jm,ja,jt,jf,ext,t,res⟩ := regular_dual_extension S tb ta ⟨n,hn⟩ a b c ev tr
  have tc := FiniteFactorization.regular_transitive (D := C) k
  have td := c.transitive (ModuleWeight.exact k tc) ev
  let := c.regular_equivalence ev
  have tu := res.transitive ext (ModuleWeight.exact k ta) en
  have nz : ∃ y : N, ¬ IsZero y := ⟨_,slice_nonzero (T := T) hn⟩
  refine ⟨eu,lu,j,jm,ja,jt,jf,ext,t,
    ext.regular_orbit td tu (𝟙_ C) (Simple.not_isZero _) ?_⟩
  rw [b.dimension tb nz,c.dimension tc ⟨𝟙_ C,Simple.not_isZero _⟩,a.dimension ta ⟨n,hn⟩,
    (e.dimension ta tb ⟨n,hn⟩).2.mp h.2,mul_comm]

end CatLib.RelativeSequence
