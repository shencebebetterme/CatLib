/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:08:52 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.FromTranslations
public import CatLib.FusionCategory.Deligne.RegularFactorization
public import CatLib.TensorCategory.Module.MultifusionSemisimpleDual

/-! # Factorization of the fusion dual from the original extension -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor ClosedSimpleClasses
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
/-- A finite tensor model of the dual of an exact module over a
fusion category is fusion in characteristic zero. -/
theorem DualModel.fusion {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C M D : Type*} [Category.{v} C] [Category.{v} M] [Category.{v} D]
    [FusionCategory k C] [FiniteTensorCategory k D] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (d : DualModel k C M D) (ex : IsExactModuleAction C M) : IsFusionCategory k D := by
  let : Projective (𝟙_ C) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  have sem (X : M) : IsFiniteSemisimple X := by
    apply semisimple_of_split_sequences _ (LocallyFinite.finite_length (k := k) X)
    intro S hs _
    let := hs.epi_g
    let := Projective.of_iso (λₗ[C] S.X₃) (ex (𝟙_ C) inferInstance S.X₃)
    exact ⟨ShortComplex.Splitting.ofExactOfSection S hs.exact (Projective.factorThru (𝟙 _) S.g)
      (Projective.factorThru_comp _ _) hs.mono_f⟩
  let := RightExactModuleFunctor.abelian k C M M
  let e := d.equiv.trans (unmopEquiv _)
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have f := DualModuleCategory.endofunctors_semisimple_of_multifusion (C := C) k sem
  exact { semisimple := isFiniteSemisimple_of_equivalence e f }

universe a b c m n
variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {A : Type a} {B : Type b} {C : Type c}
    {M : Type m} {N : Type n}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {T : DeligneTensorProduct.{v,v+1} k C M N}

/-- Gelaki 4.1(i). An exact extension with compatible original right
translations produces both fusion subcategories of the dual. -/
theorem exists_fusion_dual_factorization (h : IsExact i T)
    (ta : TransitiveAction A M) (m0 : ∃ x : M, ¬ IsZero x)
    (tr : ExteriorTranslations i T) :
    ∃ (D : Type (max c v)) (_ : Category.{v} D) (_ : FusionCategory k D)
      (E : Type (max b n v)) (_ : Category.{v} E) (_ : FusionCategory k E)
      (Q : Type (max a m v)) (_ : Category.{v} Q) (_ : FusionCategory k Q)
      (_ : DualModel k A M Q) (_ : DualModel k B N E) (_ : DualModel k C C D)
      (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (ffj : j.FullyFaithful)
      (q : Q ⥤ E) (_ : q.Monoidal) (_ : q.Additive) (_ : IsTensorFunctor k q) (ffq : q.FullyFaithful),
      (FusionImage.classes k j ffj).ExactFactorization (FusionImage.classes k q ffq) := by
  let := RingCategory.simpleUnit (C := C) k
  have tc := FiniteFactorization.regular_transitive (D := C) k
  have tb := tr.extends_action.transitive h.1 ta
  obtain ⟨x,hx⟩ := m0
  have nz : ∃ y : N, ¬ IsZero y := ⟨_,slice_nonzero (T := T) hx⟩
  obtain ⟨Q,_,_,a,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k ta) (ta.indecomposable k) ⟨x,hx⟩
  obtain ⟨E,_,_,b,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k tb) (tb.indecomposable k) nz
  obtain ⟨D,_,_,c,_,_,_,_,_,ev⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k tc) (tc.indecomposable k) ⟨𝟙_ C,Simple.not_isZero _⟩
  let := a.fusion (ModuleWeight.exact k ta)
  let := b.fusion (ModuleWeight.exact k tb)
  let := c.fusion (ModuleWeight.exact k tc)
  let := FusionCategory.ofExisting k Q
  let := FusionCategory.ofExisting k E
  let := FusionCategory.ofExisting k D
  obtain ⟨U,_,_,_,_,⟨S⟩⟩ := exists_finiteAbelianDeligne.{v,v+1} k Q C
  obtain ⟨_,_,j,_,_,_,_,ext,r,orb⟩ :=
    regular_dual_orbit S h ta ⟨x,hx⟩ a b c ev tr
  let := c.regular_equivalence ev
  obtain ⟨q,⟨_⟩,_,_,⟨ff⟩,⟨u⟩⟩ := r.embedding (𝟙_ C)
  let := ff.full
  let F := actionRight E ((slice S).obj (𝟙_ C))
  let := RingCategory.simpleUnit (C := E) k
  let := RingCategory.simpleUnit (C := Q) k
  let : PreservesFiniteColimits (Prod.sectL Q (𝟙_ C) ⋙ S.tensor.obj) := (S.tensor.property.1 _).1
  let : PreservesFiniteColimits (q ⋙ F) := preservesFiniteColimits_of_natIso u.symm
  let := preservesFiniteColimits_of_reflects_of_preserves q F
  let := isTensorFunctor_of_rightExactMonoidal k q (Simple.not_isZero _)
  exact ⟨D,inferInstance,inferInstance,E,inferInstance,inferInstance,Q,inferInstance,inferInstance,
    a,b,c,j,inferInstance,inferInstance,inferInstance,Functor.FullyFaithful.ofFullyFaithful j,
    q,inferInstance,inferInstance,inferInstance,ff,
    factor_of_orbit ext (m := 𝟙_ C) (fun X => u.app X) ff (Simple.not_isZero _)⟩

end CatLib.RelativeSequence
