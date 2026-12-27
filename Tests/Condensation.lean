/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:24:25 +08:00
-/
import results.AnyonCondensation

open CategoryTheory MonoidalCategory CatLib
noncomputable section

section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A]

example (h : IsConnectedEtaleAlgebraObject k A) : FiniteAbelianCategory k (RightModules A) :=
  RightModules.finiteAbelian_of_separable k A h.1.2

example (h : IsConnectedEtaleAlgebraObject k A) :
    letI := h.1.1
    Simple (𝟙_ (RightModules A)) := by
  let := h.1.1
  exact RightModules.simple_unit k A h

variable [IsCommMonObj A]

example : (rightModuleMonad A).free.Monoidal := inferInstance

-- Both paths around the square agree on the actual quotient defining M ⊗_A N.
example (M N : LocalModules A) :
    RightModules.tensorQuotient M.obj N.obj ≫ (LocalModules.forget A).map (β_ M N).hom =
      (β_ M.obj.A N.obj.A).hom ≫ RightModules.tensorQuotient N.obj M.obj :=
  LocalModules.quotient_braiding A M N

-- The quotient crossing is uniquely determined by the ambient braiding.
example (M N : RightModules A) (m : IsLocalModule A M) (n : IsLocalModule A N) :
    ∃! e : M ⊗ N ≅ N ⊗ M, RightModules.tensorQuotient M N ≫ e.hom.f =
      (β_ M.A N.A).hom ≫ RightModules.tensorQuotient N M := by
  refine ⟨RightModules.localCrossingIso M N m n,
    RightModules.tensorQuotient_localCrossing M N m, fun e he => ?_⟩
  apply Iso.ext
  apply (rightModuleMonad A).forget.map_injective
  exact (cancel_epi (RightModules.tensorQuotient M N)).mp
    (he.trans (RightModules.tensorQuotient_localCrossing M N m).symm)

example (M N : RightModules A) (r : Retract N M) (m : IsLocalModule A M) :
    IsLocalModule A N := by
  let : Mono r.i.f := inferInstanceAs (Mono (r.map (rightModuleMonad A).forget).i)
  exact isLocalModule_of_mono r.i m

example (t : BraidingTwist C) (h : t.θ.hom.app A = 𝟙 A) (M : LocalModules A) :
    (LocalModules.forget A).map ((LocalModules.twist A t h).θ.hom.app M) = t.θ.hom.app M.obj.A :=
  rfl
end

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

example (M N : LocalModules A) :
    letI := LocalModules.braidedFusion k A h
    letI := h.1.1
    (LocalModules.forget A).map (β_ M N).hom ≫ 𝟙 _ = (RightModules.localCrossing M.obj N.obj M.property).f := by
  let := h.1.1
  exact Category.comp_id _

example (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A) (M : LocalModules A) :
    letI := h.1.1
    (LocalModules.forget A).map ((LocalModules.ribbon k A h r ht).θ.hom.app M) = r.θ.hom.app M.obj.A := by
  rfl
end

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A] (h : IsConnectedEtaleAlgebraObject k A)

include h in
example (M N : RightModules A) (dual : Nonempty (ExactPairing M N) ∨ Nonempty (ExactPairing N M))
    (m : IsLocalModule A M) : IsLocalModule A N := by
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  rw [LocalModules.property_eq k A h] at m ⊢
  rcases dual with p | p
  · exact (LocalModules.simpleSupport k A h).property.prop_of_iso
      (rightDualIso HasRightDual.exact p.some) ((LocalModules.simpleSupport k A h).rightDual_mem m)
  · exact (LocalModules.simpleSupport k A h).property.prop_of_iso
      (leftDualIso HasLeftDual.exact p.some) ((LocalModules.simpleSupport k A h).leftDual_mem m)
end

#print axioms CatLib.RightModules.monoidal
#print axioms CatLib.RightModules.finiteAbelian_of_separable
#print axioms CatLib.RightModules.simple_unit
#print axioms CatLib.RightModules.fusion
#print axioms CatLib.RightModules.negativeFusion
#print axioms CatLib.RightModules.fpDim_carrier
#print axioms CatLib.RightModules.globalFPDim
#print axioms CatLib.isLagrangianAlgebra_iff_module_dimension
#print axioms CatLib.LocalModules.braided
#print axioms CatLib.LocalModules.braidedFusion
#print axioms CatLib.LocalModules.twist
#print axioms CatLib.LocalModules.premodular
#print axioms CatLib.LocalModules.centerEmbeddingFullyFaithful
#print axioms CatLib.LocalModules.centerEmbeddingBraided
#print axioms CatLib.LocalModules.toExtensions
#print axioms CatLib.LocalModules.extensionEquivalence
#print axioms CatLib.LocalModules.fromExtension_connectedEtale
#print axioms CatLib.LocalModules.etaleExtensionEquivalence
#print axioms CatLib.LocalModules.sequentialEquivalence
#print axioms CatLib.LocalModules.sequentialEquivalenceBraided
#print axioms CatLib.LocalModules.fpDim_carrier

section
universe v u
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A]
  (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)
  (lag : IsLagrangianAlgebra k A)

example (M : LocalModules A) :
    letI := LocalModules.braidedFusion k A h
    (LocalModules.lagrangianEquivalence k A h nd lag).functor.obj M =
      FGModuleCat.of k (𝟙_ (LocalModules A) ⟶ M) := rfl

include nd in
example :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    letI := LocalModules.braidedFusion k A h
    (TensorCategory.globalDim k C / TensorCategory.globalDim k (RightModules A)) ^ 2 =
      TensorCategory.globalDim k C ↔ ∃ e : LocalModules A ≌ FGModuleCat.{v} k,
      e.functor.Linear k ∧ Nonempty e.functor.Braided :=
  (isLagrangianAlgebra_iff_intrinsicIndex k A h nd).symm.trans
    (isLagrangianAlgebra_iff_local_vec k A h nd)
end

#print axioms CatLib.LocalModules.lagrangianEquivalenceBraided
#print axioms CatLib.isLagrangianAlgebra_iff_local_vec

section LocalDimension
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A]
  (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)
include nd

example :
    letI := LocalModules.braidedFusion k A h
    IsMugerNondegenerate (LocalModules A) := LocalModules.nondegenerate k A h nd

example :
    letI := LocalModules.braidedFusion k A h
    letI := (LocalModules.braidedFusion k A h).rigid
    fusionGlobalFPDim (C := LocalModules A) k = fusionGlobalFPDim (C := C) k / fusionFPDim k A ^ 2 :=
  LocalModules.globalFPDim k A h nd

example (lag : IsLagrangianAlgebra k A) (M : LocalModules A) :
    letI := LocalModules.braidedFusion k A h
    ∃ n : ℕ, Nonempty (M ≅ ⨁ fun _ : Fin n => 𝟙_ (LocalModules A)) :=
  (isLagrangianAlgebra_iff_local_units k A h nd).mp lag M

-- Reversing both sides gives the convention of the wall category.
set_option backward.isDefEq.respectTransparency false in
example :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    let H := (CentralCondensation.induction A).prod (LocalModules.centerEmbedding A) ⋙
      tensor (Center (RightModules A))
    ∃ m : H.Monoidal,
    @TensorCategory.IsProdBraided C _ _ _ (LocalModules A) _ _ (reverseBraiding (LocalModules A))
      (Center (RightModules A)) _ _ (reverseBraiding (Center (RightModules A))) H m := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let H := (CentralCondensation.induction A).prod (LocalModules.centerEmbedding A) ⋙
    tensor (Center (RightModules A))
  have hb := (CentralCondensation.center_isDeligneProduct k A h nd).2
  let mon {T : C × LocalModules A ⥤ Center (RightModules A)} {m : T.Monoidal}
      (_ : @TensorCategory.IsProdBraided C _ _ (reverseBraiding C) (LocalModules A) _ _ _
        (Center (RightModules A)) _ _ _ T m) := m
  refine ⟨mon hb, ?_⟩
  intro X Y M N
  exact (CommSq.vert_inv (g := β_ (H.obj (Y,N)) (H.obj (X,M)))
    (h := H.mapIso ((β_ X Y).symm.prod (β_ N M))) ⟨hb Y X N M⟩).w
end LocalDimension

section CenterDecomposition
universe u
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {C : Type (u+1)}
  [Category.{u} C] [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A]
  (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)
include nd

-- The comparison is evaluated on the actual exterior product of X and the local module M.
example {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P] :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    letI := LocalModules.braidedFusion k A h
    letI : BraidedCategory (C × LocalModules A) :=
      @productBraiding C (LocalModules A) _ _ _ _ (reverseBraiding C) _
    ∀ (T : DeligneTensorProduct.{u,u+1} k C (LocalModules A) P) (X : C) (M : LocalModules A),
      (CentralCondensation.centerFactorization k A h nd T).equivalence.functor.obj (T.tensor.obj.obj (X,M)) ≅
        (CentralCondensation.induction A).obj X ⊗ (LocalModules.centerEmbedding A).obj M := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := LocalModules.braidedFusion k A h
  let : BraidedCategory (C × LocalModules A) :=
    @productBraiding C (LocalModules A) _ _ _ _ (reverseBraiding C) _
  intro T X M
  exact (CentralCondensation.centerFactorization k A h nd T).comparison.app (X,M)
end CenterDecomposition

#print axioms CatLib.LocalModules.nondegenerate
#print axioms CatLib.LocalModules.globalFPDim
#print axioms CatLib.CentralCondensation.inductionBraided
#print axioms CatLib.CentralCondensation.inductionFullyFaithful
#print axioms CatLib.CentralCondensation.centerFactorization
#print axioms CatLib.CentralCondensation.negativeCenterFactorization
#print axioms CatLib.LocalModules.reverseEquivalenceBraided
#print axioms CatLib.isLagrangianAlgebra_iff_local_units

section Extensions
open MonObj
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B] [IsCommMonObj B] (u : A ⟶ B) [IsMonHom u]

example : (LocalModules.ofExtension u).obj.a = B ◁ u ≫ μ[B] := rfl

variable [IsCommMonObj A] [Limits.HasCoequalizers C]
  [∀ X : C, Limits.PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, Limits.PreservesColimitsOfSize.{0,0} (tensorRight X)]

example : CommMon (LocalModules A) ≌ Under (CommMon.mk A) := LocalModules.extensionEquivalence A

example : (LocalModules.extensionMap A (LocalModules.fromExtension u)).hom.hom = u := rfl
end Extensions

section EtaleExtensions
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A] (base : IsSeparableAlgebraObject A)
example (D : Under (CommMon.mk A))
    (localEtale : IsConnectedEtaleAlgebraObject k (LocalModules.liftUnder D).X) :
    IsConnectedEtaleAlgebraObject k D.right.X :=
  (LocalModules.liftUnder_connectedEtale_iff k A base D).mp localEtale
end EtaleExtensions

section SequentialTensor
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A] [Limits.HasCoequalizers C]
  [∀ X : C, Limits.PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, Limits.PreservesColimitsOfSize.{0,0} (tensorRight X)]
  (B : CommMon (LocalModules A))
  [Limits.HasCoequalizers (LocalModules A)]
  [∀ X : LocalModules A, Limits.PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : LocalModules A, Limits.PreservesColimitsOfSize.{0,0} (tensorRight X)]

example (M N : LocalModules B.X) :
    letI := B.comm
    letI := ((LocalModules.ambientAlgebra A).obj B).comm
    IsIso (LocalModules.flattenTensorator A B M N) :=
  LocalModules.isIso_flattenTensorator A B M N

example :
    letI := B.comm
    letI := ((LocalModules.ambientAlgebra A).obj B).comm
    (LocalModules.sequentialEquivalence A B).functor.Braided :=
  LocalModules.sequentialEquivalenceBraided A B
end SequentialTensor

section Sequential
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A] (hA : IsConnectedEtaleAlgebraObject k A)
  (B : CommMon (LocalModules A)) (hB : connectedEtale k (LocalModules A) B)

example (M : LocalModules B.X) :
    ((LocalModules.sequentialEquivalence A B).functor.obj M).obj.a =
      RightModules.tensorQuotient M.obj.A.obj B.X.obj ≫ (LocalModules.forget A).map M.obj.a :=
  LocalModules.flatten_action A B M.obj

example :
    letI := LocalModules.braidedFusion k A hA
    letI := (LocalModules.braidedFusion k A hA).rigid
    letI := B.comm
    letI := ((LocalModules.ambientAlgebra A).obj B).comm
    (LocalModules.sequentialEquivalence A B).functor.Braided :=
  by
    letI := LocalModules.braidedFusion k A hA
    letI := (LocalModules.braidedFusion k A hA).rigid
    exact LocalModules.sequentialEquivalenceBraided A B
end Sequential

section CentralLift
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A]
  (h : IsSeparableAlgebraObject A)
include k in
example (M : LocalModules A) (T : RightModules A) :
    let := RightModules.rigid k A h
    (((LocalModules.centerEmbedding A).obj M).2.β T).hom = RightModules.localCrossing M.obj T M.property := by
  let := RightModules.rigid k A h
  rfl
include k in
example (X : C) :
    let := RightModules.rigid k A h
    ((CentralCondensation.induction A).obj X).1 ≅ (rightModuleMonad A).free.obj X := by
  let := RightModules.rigid k A h
  exact (CentralCondensation.inductionForgetIso A).app X

example (X : C) (loc : IsLocalModule A ((rightModuleMonad A).free.obj X)) : Centralizes X A :=
  (isLocalModule_free_iff A X).mp loc

end CentralLift

#print axioms CatLib.CentralCondensation.local_essImage_iff
#print axioms CatLib.CentralCondensation.fullyFaithful
#print axioms CatLib.CentralCondensation.inductionForgetIso
#print axioms CatLib.isLocalModule_free_iff

section Dagger
variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [UnitaryMonoidalCategory C] {A : C} [MonObj A] (h : IsNormalizedQSystem A)

example (X : C) : h.daggerModule.FullSubcategory :=
  ⟨(rightModuleMonad A).free.obj X, h.daggerModule_free X⟩

example {M N : h.daggerModule.FullSubcategory} (f : M ⟶ N) :
    (dagger f).hom.f = dagger f.hom.f := rfl

example (M : h.daggerModule.FullSubcategory) : dagger M.obj.a ≫ M.obj.a = 𝟙 M.obj.A :=
  h.action_coisometry M.property

example (M : h.daggerModule.FullSubcategory) :
    ∃ (X : C) (p : Retract M.obj ((rightModuleMonad A).free.obj X)), dagger p.i.f = p.r.f :=
  (h.daggerModule_iff_free_daggerRetract M.obj).mp M.property
end Dagger

#print axioms CatLib.IsNormalizedQSystem.dagger_linear
#print axioms CatLib.IsNormalizedQSystem.isFrobenius
#print axioms CatLib.IsNormalizedQSystem.daggerModule_iff_free_daggerRetract

section
open CategoryTheory.Limits CategoryTheory.Idempotents
variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [UnitaryMonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A]
  (h : IsNormalizedQSystem A) (ub : ∀ X Y : C, IsUnitaryIso (β_ X Y))
  {M N : RightModules A} (m : h.daggerModule M) (n : h.daggerModule N)

example : dagger (h.orthogonalTensor ub m n).obj.p = (h.orthogonalTensor ub m n).obj.p :=
  (h.orthogonalTensor ub m n).property

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

example : (h.orthogonalTensorIso ub m n).hom.f = RightModules.tensorQuotient M N := rfl
end

#print axioms CatLib.IsNormalizedQSystem.orthogonalTensorIso
#print axioms CatLib.IsNormalizedQSystem.orthogonalBraiding_unitary

section
variable {C : Type*} [Category* C] [UnitaryFusionCategory C] {A : C} [MonObj A] (h : IsNormalizedQSystem A)

example {M N : h.daggerModule.FullSubcategory} (f : M ⟶ N) :
    (h.moduleCStar.homNorm M N).norm f = CStarCategory.norm f.hom.f := rfl

example {M N : h.daggerModule.FullSubcategory} (f : M ⟶ N) :
    ∃ a : M ⟶ M, f ≫ dagger f = a ≫ dagger a := h.moduleCStar.comp_dagger_positive f
end

#print axioms CatLib.IsNormalizedQSystem.moduleCStar
#print axioms CatLib.IsNormalizedQSystem.localModuleCStar

section UnitaryCondensation
variable {C : Type*} [Category* C] [UnitaryFusionCategory C] [BraidedCategory C]
  {A : C} [MonObj A] [IsCommMonObj A] (h : IsNormalizedQSystem A)
  (ub : ∀ X Y : C, IsUnitaryIso (β_ X Y)) (hc : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)

example (M : RightModules A) : h.daggerModule.ι.obj (h.daggerEquivalence.inverse.obj M) ≅ M :=
  h.daggerEquivalence.counitIso.app M

example (X Y Z : h.daggerModule.FullSubcategory) :
    letI := h.moduleUnitaryFusion ub hc
    IsUnitaryIso (α_ X Y Z) :=
  (h.moduleUnitaryFusion ub hc).unitaryMonoidal.associator_unitary X Y Z

example (M N : h.localDaggerModules.FullSubcategory) :
    letI := h.localUnitaryFusion ub hc
    dagger (β_ M N).hom = (β_ M N).inv := h.localBraiding_unitary ub M N
end UnitaryCondensation

#print axioms CatLib.IsNormalizedQSystem.daggerEquivalence
#print axioms CatLib.IsNormalizedQSystem.localDaggerEquivalence
#print axioms CatLib.IsNormalizedQSystem.moduleUnitaryFusion
#print axioms CatLib.IsNormalizedQSystem.localUnitaryFusion
#print axioms CatLib.IsNormalizedQSystem.localBraiding_unitary


section BraidedBaseChange
open CategoryTheory.Limits
open scoped CategoryTheory.Obj
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] [HasCoequalizers C] [HasCoequalizers D]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  (E : C ≌ D) [E.functor.Braided] (A : C) [MonObj A] [IsCommMonObj A]

local instance : IsCommMonObj (E.functor.obj A) := (E.functor.mapCommMon.obj (CommMon.mk A)).comm

example (M N : RightModules A) :
    (RightModules.mapAlgebra E.functor A).obj M ⊗ (RightModules.mapAlgebra E.functor A).obj N ≅
      ((RightModules.mapAlgebra E.functor A).asEquivalence.functor.obj (M ⊗ N)) := by
  letI := RightModules.mapAlgebraMonoidal E.functor A
  exact Functor.Monoidal.μIso _ M N

example : letI := RightModules.negativeMonoidal A
    letI := RightModules.negativeMonoidal (E.functor.obj A)
    (RightModules.mapAlgebra E.functor A).asEquivalence.functor.Monoidal :=
  RightModules.mapAlgebraNegativeMonoidal E.functor A
end BraidedBaseChange

#print axioms CatLib.RightModules.mapAlgebraMonoidal
#print axioms CatLib.RightModules.mapAlgebraNegativeMonoidal

#print axioms CatLib.TensorCategory.IsDeligneProduct.globalDim_eq_mul
#print axioms CatLib.CentralCondensation.center_isDeligneProduct
#print axioms CatLib.LocalModules.intrinsicDim
#print axioms CatLib.isLagrangianAlgebra_iff_intrinsicIndex
#print axioms CatLib.RightModules.ribbonScalarDim_eq_index
#print axioms CatLib.RightModules.ribbonTrace_twist_eq_zero_of_not_local
#print axioms CatLib.LocalModules.intrinsicDim_mul_sq_ribbonDim

section Ribbon
open CatLib.TensorCategory

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
    (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A)

example (hm : r.IsModular k) (M : LocalModules A) (ε : ℤˣ) :
    letI := LocalModules.braidedFusion k A h
    let l := LocalModules.ribbon k A h r ht
    let a := ribbonScalarDim k r.θ A
    a ≠ 0 ∧ l.IsModular k ∧
      ribbonScalarDim k l.θ M = ribbonScalarDim k r.θ M.obj.A / a ∧
      premodularDim k l.θ = premodularDim k r.θ / a ^ 2 ∧
      gaussSum k l.θ ε = gaussSum k r.θ ε / a := by
  let := LocalModules.braidedFusion k A h
  obtain ⟨hl, hd, hg⟩ := LocalModules.modularData k A h r ht hm
  have e : ribbonScalarDim k r.θ A = FusionCenter.pivotalDimension k r.toPivotal A := by
    rw [FusionCenter.ribbonScalarDim_eq_trace, FusionCenter.ribbonTrace_id_eq_pivotalDimension]
  refine ⟨?_, hl, LocalModules.ribbonScalarDim_eq_div k A h r ht M, ?_, ?_⟩
  · rw [e]; exact h.pivotalDimension_ne_zero r ht
  · rw [e]; exact hd
  · rw [e]; exact hg ε
end Ribbon
