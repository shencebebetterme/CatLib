/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:30:58 +08:00
-/
import results.CategoricalMoritaTheory

open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib
open scoped MonoidalLeftAction
noncomputable section

variable (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]

example (m : M) (X : C) :
    ((ModuleFunctor.regularEquivalence C M).inverse.obj m).toFunctor.obj X = X ⊙ₗ m := rfl

example {F G : ModuleFunctor C C M} (a : F ⟶ G) :
    (ModuleFunctor.regularEquivalence C M).functor.map a = a.hom.app (𝟙_ C) := rfl

example (F : ModuleFunctor C C M) (X : C) : X ⊙ₗ F.toFunctor.obj (𝟙_ C) ≅ F.toFunctor.obj X :=
  (ModuleFunctor.forget.mapIso (ModuleFunctor.regularComparison F)).app X

#print axioms CatLib.ModuleFunctor.regularEquivalence

section
variable [RigidCategory C] (k : Type*) [Field k] [Abelian M] [Linear k M]
  [FiniteAbelianCategory k M] (ss : ∀ m : M, IsFiniteSemisimple m)

example (F : DualModuleCategory C M k) :
    letI := dualModuleCategoryRigid k C M ss
    Fᘁ ⊗ F ⟶ 𝟙_ (DualModuleCategory C M k) := by
  letI := dualModuleCategoryRigid k C M ss
  exact ε_ F (Fᘁ)
end

#print axioms CatLib.ModuleAdjunction.exactPairing
#print axioms CatLib.dualModuleCategoryRigid

section
variable [RigidCategory C] (k : Type*) [Field k] [Abelian M] [Linear k M]
  [∀ X : C, (actionLeft M X).Linear k]

example (F : DualModuleCategory C M k) (m : M) : F ⊙ₗ m = F.unmop.obj.toFunctor.obj m := rfl

example (X Y : C) (m : M) :
    (Functor.LaxMonoidal.μ (DualModuleCategory.doubleDualAction k C M) X Y).unmop.hom.hom.app m =
      (αₗ X Y m).inv := rfl
end

#print axioms CatLib.DualModuleCategory.doubleDualAction
#print axioms CatLib.DualModuleCategory.regularDoubleDualIsEquivalence

section DoubleDual
variable {B N : Type*} [Category* B] [Category* N] (k : Type*) [Field k] [FusionCategory k B]
  [Abelian N] [Linear k N] [MonoidalLeftAction B N] [LinearModuleCategory B N k]
  (ss : ∀ n : N, IsFiniteSemisimple n) (s : N) (nz : ¬ CategoryTheory.Limits.IsZero s)

example (F : DualModuleCategory (DualModuleCategory B N k) N k) :
    ∃ X : B, Nonempty ((DualModuleCategory.doubleDualAction k B N).obj X ≅ F) := by
  let := DualModuleCategory.doubleDualIsEquivalence (C := B) k ss s nz
  exact Functor.EssSurj.mem_essImage _ F
end DoubleDual

#print axioms CatLib.DualModuleCategory.doubleDualIsEquivalence

section FiniteDual
universe v u w
variable (k : Type*) [Field k] [IsAlgClosed k] {B : Type u} [Category.{v} B] [FusionCategory k B]
  {N : Type w} [Category.{v} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
  [MonoidalLeftAction B N] [LinearModuleCategory B N k] [Nonempty (SimpleClass N)]
  (ss : ∀ n : N, IsFiniteSemisimple n) (irr : IsIndecomposableSemisimpleAction (C := B) (M := N))

example : FiniteTensorCategory k (DualModuleCategory B N k) :=
  DualModuleCategory.finiteTensor k ss irr
end FiniteDual

#print axioms CatLib.FiniteAbelianCategory.ofProjectiveSeparator
#print axioms CatLib.MonadAlgebras.finiteAbelian
#print axioms CatLib.DualModuleCategory.finiteTensor

section
variable {D : Type*} [Category* D] (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k D]
  (A : D) [MonObj A]

example : IsCommMonObj (FullCenter.ofFusion k A).obj := inferInstance

example (X m : D) :
    (((regularMoritaDualEquivalence k D).equiv.functor.obj
      (MonoidalOpposite.mop X)).unmop.obj.toFunctor.obj m) = m ⊗ X := rfl

example (X Y m : D) :
    (Functor.LaxMonoidal.μ (regularMoritaDualEquivalence k D).equiv.functor
      (MonoidalOpposite.mop X) (MonoidalOpposite.mop Y)).unmop.hom.hom.app m =
        (α_ m Y X).hom := rfl

example (B : Mon D) (P : Bimod (Mon.mk A) B) (M : RightModules A) :
    ((tensorByBimodule.bimoduleEquivalence k (Mon.mk A) B).functor.obj P).obj.toFunctor.obj M =
      (tensorByBimodule P).obj M := rfl

example (B : Mon D) (F : RightExactModuleFunctor D (RightModules A) (RightModules B.X) k) :
    ((tensorByBimodule.bimoduleEquivalence k (Mon.mk A) B).inverse.obj F).X =
      (F.obj.toFunctor.obj (RightModules.regular A)).A := rfl

example (X Y : D) :
    (RelativeDeligneTensorProduct.regularSelf k D).tensor.obj.toFunctor.obj (X,Y) = X ⊗ Y := rfl

example (Z : Center D) (z : Z.1 ⟶ A) (hz : IsCentralMap A Z z) :
    ((FullCenter.ofFusion k A).lift z hz).f ≫ (FullCenter.ofFusion k A).map = z :=
  (FullCenter.ofFusion k A).fac z hz

example (B : D) [MonObj B] (h : AlgebraMoritaEquivalent (Mon.mk A) (Mon.mk B)) :
    Nonempty (CommMon.mk (FullCenter.ofFusion k A).obj ≅ CommMon.mk (FullCenter.ofFusion k B).obj) :=
  FullCenter.algebraIso_of_morita (FullCenter.ofFusion k A) (FullCenter.ofFusion k B) h
end

#print axioms CatLib.FullCenter.ofFusion
#print axioms CatLib.FullCenter.commAlgebra
#print axioms CatLib.FullCenter.algebraIso_of_morita

section FullCenterClassification
universe u v w w'
open SemisimpleModuleModel
attribute [local instance] FusionCenter.centerRigid FusionCategory.center finiteAbelian
variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    {V : Type u} [Category.{v} V] [FusionCategory k V]

-- No choice of an algebra presentation, or common universe of module objects.
example {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction V M]
    [LinearModuleCategory V M k] [FiniteAbelianCategory k M] [Nonempty (SimpleClass M)]
    {N : Type w'} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction V N]
    [LinearModuleCategory V N k] [FiniteAbelianCategory k N] [Nonempty (SimpleClass N)]
    (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n)
    (iM : IsIndecomposableSemisimpleAction (C := V) (M := M))
    (iN : IsIndecomposableSemisimpleAction (C := V) (M := N))
    {L R : Mon (Center V)} (p : ActionEnd.IsFullCenter k V M L)
    (q : ActionEnd.IsFullCenter k V N R) :
    Nonempty (L ≅ R) ↔ Nonempty (ModuleEquivalence V M N) :=
  fullCenter_iso_iff (k := k) (C := V) ⟨M,sM,inferInstance,iM⟩ ⟨N,sN,inferInstance,iN⟩ p q

-- Every Lagrangian algebra occurs for exactly one module equivalence class.
example (L : Mon (Center V)) (h : IsLagrangianAlgebra k L.X) :
    ∃! x, fullCenterEquiv k V x = ⟨CondensableAlgebraClass.of h.1,h.2⟩ :=
  (fullCenterEquiv k V).bijective.existsUnique _

example (X : SemisimpleModuleModel.{max u v} k V) (L : Mon (Center V))
    (h : IsLagrangianAlgebra k L.X) :
    fullCenterEquiv k V (Quotient.mk _ X) = ⟨CondensableAlgebraClass.of h.1,h.2⟩ ↔
      ActionEnd.IsFullCenter k V X.carrier L :=
  X.fullCenterClass_eq_iff_isFullCenter L h

#print axioms ActionEnd.IsFullCenter.iso_iff
#print axioms exists_fullCenter
#print axioms fullCenterEquiv
end FullCenterClassification
#print axioms CatLib.FusionCenter.globalFPDim_of_center_equivalence
#print axioms CatLib.RelativeDeligneTensorProduct.regularRight
#print axioms CatLib.RelativeDeligneTensorProduct.regularSelf
#print axioms CatLib.areCategoricallyMoritaEquivalent_refl
#print axioms CatLib.tensorByBimodule.bimoduleEquivalence
#print axioms CatLib.regularDualFusion
#print axioms CatLib.dualUnitEndEquiv

section
variable {C : Type*} [Category* C] (k : Type*) [Field k] [FusionCategory k C] (A : Mon C)

example (F : DualModuleCategory C (RightModules A.X) k) :
    ((DualModuleCategory.algebraPresentation k A).functor.obj F).A.A =
      (F.unmop.obj.toFunctor.obj (RightModules.regular A.X)).A := rfl

example [IsAlgClosed k] [Nonempty (SimpleClass (RightModules A.X))]
    (sep : IsSeparableAlgebraObject A.X)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X)) :
    FusionCategory k (DualModuleCategory C (RightModules A.X) k) :=
  DualModuleCategory.algebraModuleFusion k A sep irr
end

#print axioms CatLib.DualModuleCategory.algebraModuleMultifusion
#print axioms CatLib.DualModuleCategory.algebraModuleFusion
#print axioms CatLib.DualModuleCategory.fpDim_evaluation
#print axioms CatLib.DualModuleCategory.globalFPDim_algebraModuleDual

section
variable {k C : Type*} [CommSemiring k] [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear k C]

example (F : LinearBraidedEquivalence k C C) :
    BraidedAutEquivClass.of F.symm * BraidedAutEquivClass.of F = 1 := by simp

example (F G : LinearBraidedEquivalence k C C) :
    BraidedAutEquivClass.of F = BraidedAutEquivClass.of G ↔
      ∃ e : F.equiv.functor ≅ G.equiv.functor, e.hom.IsMonoidal := BraidedAutEquivClass.of_eq_iff
end

#print axioms CatLib.BraidedAutEquivClass.instGroup

section BimoduleActions
open MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction
variable (k : Type*) [Field k] {C D M : Type*} [Category* C] [Category* D] [Category* M]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [Abelian C] [Abelian D] [Abelian M]
  [Linear k C] [Linear k D] [Linear k M] (e : MoritaDualEquivalence (C := C) (D := D) k M)

example (m : M) (Y : D) :
    letI := e.rightAction
    m ⊙ᵣ Y = ((e.equiv.functor.obj (mop Y)).unmop.obj.toFunctor.obj m) := rfl

example (X : C) (m : M) (Y : D) :
    letI := e.rightAction
    X ⊙ₗ (m ⊙ᵣ Y) ≅ (X ⊙ₗ m) ⊙ᵣ Y := by
  letI := e.rightAction
  letI := e.bimoduleCategory
  exact Functor.LeftLinear.μₗIso (MonoidalRightAction.actionRight M Y) X m
end BimoduleActions

section RegularInverse
universe v u
variable (k : Type*) [Field k] (C P : Type u) [Category.{v} C] [Category.{v} P]
  [Abelian C] [Abelian P] [Linear k C] [Linear k P] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := C) (N := C) (P := P) k)

example : P ≌ C := T.comparison (InverseBimoduleCategories.regular k C).left.toRelativeDeligneTensorProduct

example (X Y : C) :
    let U := (InverseBimoduleCategories.regular.{v,u} k C).right
    U.tensor.obj.toFunctor.obj (X,Y) = X ⊗ Y := rfl
end RegularInverse

#print axioms CatLib.MoritaDualEquivalence.bimoduleCategory
#print axioms CatLib.RelativeDeligneTensorProduct.comparison
#print axioms CatLib.InverseBimoduleCategories.regular

section RelativeAlgebras
universe v u
open CategoryTheory.Limits
attribute [local instance] LeftActionModules.rightAction
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (A B : Mon C)
  {P : Type (max u v)} [Category.{v} P] [Abelian P] [Linear k P]
  (T : RelativeDeligneTensorProduct.{v,max u v} (C := C) (M := LeftActionModules C A.X) (N := RightModules B.X) (P := P) k)

example : P ≌ Bimod A B := LeftActionModules.bimoduleComparison k A B T

example (L : LeftActionModules C A.X) (R : RightModules B.X) :
    let T := LeftActionModules.relativeDeligneBimodules.{v,u} k A B
    (T.tensor.obj.toFunctor.obj (L,R)).A.A = L.A ⊗ R.A := rfl
end RelativeAlgebras

#print axioms CatLib.LeftActionModules.relativeDeligne
#print axioms CatLib.LeftActionModules.bimoduleComparison


section ReconstructedProduct
universe v u w vD uD
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FusionCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
  [MonoidalRightAction C M]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Linear k]
  [∀ X : C, (MonoidalRightAction.actionRight M X).Linear k]
  {N : Type*} [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [LinearModuleCategory C N k] (ss : ∀ m : M, IsFiniteSemisimple m)
local instance (X : C) : CategoryTheory.Limits.PreservesFiniteColimits (actionLeft N X) :=
  (actionLeft_exact X).2

example (D : Type uD) [Category.{vD} D] [Abelian D] [Linear k D]
    (B : RightExactBalancedFunctor C M N D k) :
    ∃ (A : Mon C) (T : RelativeDeligneTensorProduct.{vD,uD} (C := C) (M := M) (N := N)
      (P := LeftActionModules N A.X) k), Nonempty (T.tensor.obj.postcompose (T.lift B).obj ≅ B.obj) := by
  obtain ⟨A, ⟨T⟩⟩ := RelativeDeligneTensorProduct.exists_of_finiteSemisimple (C := C) (N := N) k ss
  exact ⟨A, T, ⟨T.liftIso B⟩⟩
end ReconstructedProduct

#print axioms CatLib.ModuleFunctor.linearOfAction
#print axioms CatLib.RelativeDeligneTensorProduct.ofRightEquivalence
#print axioms CatLib.RelativeDeligneTensorProduct.exists_of_finiteSemisimple


section MoritaDimension
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D] {A : Mon C} [Nonempty (SimpleClass (RightModules A.X))]
  (e : MoritaDualEquivalence (C := C) (D := D) k (RightModules A.X))
  (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X))
  (ss : ∀ m : RightModules A.X, IsFiniteSemisimple m)

example : fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k :=
  e.globalFPDim_of_algebraModules ss irr
omit [Nonempty (SimpleClass (RightModules A.X))] in
example (ex : IsExactModuleAction C (RightModules A.X)) :
    fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k :=
  e.globalFPDim_of_exactAlgebraModules ex
end MoritaDimension

#print axioms CatLib.MoritaDualEquivalence.globalFPDim_of_algebraModules

#print axioms CatLib.MoritaDualEquivalence.finiteAbelian
#print axioms CatLib.MoritaDualEquivalence.globalFPDim_of_exactAlgebraModules

section GeneralMoritaDimension
universe v u w
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [FusionCategory k C] {D : Type*} [Category* D] [FusionCategory k D]

example (h : AreCategoricallyMoritaEquivalent.{w,v} k C D) :
    fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k :=
  h.globalFPDim
end GeneralMoritaDimension

#print axioms CatLib.ModuleEquivalence.dualEquivalence
#print axioms CatLib.AreCategoricallyMoritaEquivalent.globalFPDim

section TensorEquivalences
universe u v
variable {k B : Type*} {A : Type u} [Field k] [Category.{v} A] [Category* B] [FusionCategory k A] [FusionCategory k B]
  (e : A ≌ B) [e.functor.Monoidal] [e.functor.Linear k]

example : HaveEquivalentCenters k A B := .ofTensorEquivalence e
example : AreCategoricallyMoritaEquivalent.{u,v} k A B := areCategoricallyMoritaEquivalent_of_tensorEquivalence e
example (Z : Center A) : ((FusionCenter.braidedEquivalence (k := k) e).equiv.functor.obj Z).1 = e.functor.obj Z.1 := rfl
end TensorEquivalences

#print axioms CatLib.FusionCenter.braidedEquivalence
#print axioms CatLib.areCategoricallyMoritaEquivalent_of_tensorEquivalence

section MoritaCenters
universe w v u
variable {k : Type*} [Field k] {A : Type u} [Category.{v} A] [FusionCategory k A]
  {B : Type*} [Category* B] [FusionCategory k B]

example (h : AreCategoricallyMoritaEquivalent.{w,v} k A B) : HaveEquivalentCenters k A B :=
  h.equivalentCenters

variable {N : Type*} [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction A N]
  [LinearModuleCategory A N k] (t : MoritaDualEquivalence (C := A) (D := B) k N)
  (ex : IsExactModuleAction A N)

example : LinearBraidedEquivalence k (Center A) (Center B) := t.braidedCenterEquivalence ex
example (Z : Center A) (n : N) : (ModuleFunctor.centralTranslation Z).toFunctor.obj n = Z.1 ⊙ₗ n := rfl
end MoritaCenters

#print axioms CatLib.DualModuleCategory.centerEquivalence
#print axioms CatLib.AreCategoricallyMoritaEquivalent.equivalentCenters

section CanonicalAlgebra
variable (k : Type*) [Field k] [IsAlgClosed k] (B : Type*) [Category* B] [FusionCategory k B]

example : IsCommMonObj (FusionCenter.canonicalAlgebra k B).X :=
  inferInstanceAs (IsCommMonObj (TensorFunctor.inducedUnitAlgebra (FusionCategory.centralInductionAdjunction k B)).X)

example (V : B) : ((FusionCenter.canonicalAlgebraModules k B).toFunctor.obj V).A =
    (FusionCategory.centralInduction k B).obj V := rfl

example : Module.finrank k (𝟙_ (Center B) ⟶ (FusionCenter.canonicalAlgebra k B).X) = 1 :=
  FusionCenter.canonicalAlgebra_connected k B

example [CharZero k] : letI := FusionCategory.center k B;
    IsLagrangianAlgebra k (FusionCenter.canonicalAlgebra k B).X :=
  FusionCenter.canonicalAlgebra_lagrangian k B

example [CharZero k] :
    ∃ s, IsBimoduleComultiplication s ∧ s ≫ MonObj.mul (X := (FusionCenter.canonicalAlgebra k B).X) = 𝟙 _ :=
  FusionCenter.canonicalAlgebra_separable k B
end CanonicalAlgebra

#print axioms CatLib.FusionCenter.canonicalAlgebraModules
#print axioms CatLib.FusionCenter.canonicalAlgebra_dimension
#print axioms CatLib.FrobeniusPairing.separable_of_drinfeldTrace
#print axioms CatLib.FusionCenter.canonicalAlgebra_lagrangian

section TransportedAlgebra
variable {k : Type*} [Field k] [IsAlgClosed k] {B V : Type*} [Category* B] [Category* V]
  [FusionCategory k B] [FusionCategory k V]
  (E : LinearBraidedEquivalence k (Center B) (Center V))

example (b : B) : ((FusionCenter.transportedAlgebraModules E).functor.obj b).A =
    E.equiv.functor.obj ((FusionCategory.centralInduction k B).obj b) := rfl

example [CharZero k] (h : HaveEquivalentCenters k B V) :
    letI := FusionCategory.center k V
    ∃ A : Mon (Center V), IsLagrangianAlgebra k A.X ∧ ∃ e : B ≌ RightModules A.X, e.functor.Linear k :=
  h.exists_lagrangian_modules
end TransportedAlgebra

#print axioms CatLib.HaveEquivalentCenters.exists_lagrangian_modules

section Separability
variable {k : Type*} [Field k] {V : Type*} [Category* V] [FusionCategory k V]
  {A B : Mon V} (e : ModuleEquivalence V (RightModules A.X) (RightModules B.X))
  [e.toFunctor.Linear k]

example (s : IsSeparableAlgebraObject A.X) : IsSeparableAlgebraObject B.X :=
  (e.separable_iff k A).mp s

example [Projective ((Bimodule.toActionModules A A).obj (Bimod.regular A))] :
    IsSeparableAlgebraObject A.X := Bimodule.separable_of_projective_regular A
end Separability

#print axioms CatLib.DualModuleCategory.separable_iff_semisimple
#print axioms CatLib.ModuleEquivalence.separable_iff

section ActionAdjoint
variable {k : Type*} [Field k] [IsAlgClosed k] {V N : Type*} [Category* V] [FusionCategory k V]
  [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction V N] [LinearModuleCategory V N k]
  [FiniteAbelianCategory k N] (ss : ∀ n : N, IsFiniteSemisimple n)
local instance (X : V) : CategoryTheory.Limits.PreservesFiniteColimits (actionLeft N X) :=
  (actionLeft_exact X).2

include ss in
example : (LinearAction.functor k N V).IsRightAdjoint := by
  let (n : N) : (actionRight V n).Additive := Functor.additive_of_preserves_binary_products _
  exact LinearAction.isRightAdjoint k (split_of_isAlgClosed N k) ss (IsMultifusionCategory.semisimple (k := k))
end ActionAdjoint

#print axioms CatLib.LinearAction.isRightAdjoint
#print axioms CatLib.TensorFunctor.unit_leftProjection
#print axioms CatLib.TensorFunctor.unit_rightProjection

section RelativeAdjoint
variable {V W : Type*} [Category* V] [Category* W] [MonoidalCategory V] [MonoidalCategory W]
  [RigidCategory V] {F : V ⥤ W} [F.Monoidal] {G : W ⥤ V} (a : G ⊣ F)
  {I : V ⥤ Center V} (i : Center.forget V ⊣ I) (P : RelativeCenter F) (X : V)

example : ((RelativeCenter.liftAdjunction a).1.obj P).1 = G.obj P.1 := rfl

example (u : P ⟶ (RelativeCenter.push F).obj (I.obj X)) :
    RelativeCenter.inductionHomEquiv a P i X u = u.f ≫ F.map (i.counit.app X) :=
  RelativeCenter.inductionHomEquiv_apply a P i X u

example [IsSplitMono (i.unit.app (𝟙_ (Center V)))] [HasRightDual P]
    {Q : RelativeCenter F} (j : P ⟶ Q) [IsSplitMono j.f] : IsSplitMono j :=
  RelativeCenter.splitMono_of_forget a P i j
end RelativeAdjoint

#print axioms CatLib.RelativeCenter.liftAdjunction
#print axioms CatLib.RelativeCenter.splitMono_of_forget

section SemisimpleDual
universe v u w
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {V : Type u} [Category.{v} V]
  [FusionCategory k V] {N : Type w} [Category.{v} N] [Abelian N] [Linear k N]
  [MonoidalLeftAction V N] [LinearModuleCategory V N k] [FiniteAbelianCategory k N]
  (ss : ∀ n : N, IsFiniteSemisimple n)

example : MultifusionCategory k (DualModuleCategory V N k) := DualModuleCategory.multifusion k ss

example [Nonempty (SimpleClass N)] (irr : IsIndecomposableSemisimpleAction (C := V) (M := N)) :
    FusionCategory k (DualModuleCategory V N k) := DualModuleCategory.fusion k ss irr

example {P Q : DualModuleCategory V N k} (f : P ⟶ Q) [Mono f] (s : N) [Simple s] :
    Mono (f.unmop.hom.hom.app s) := DualModuleCategory.mono_app_simple k ss f s
end SemisimpleDual

#print axioms CatLib.DualModuleCategory.multifusion
#print axioms CatLib.DualModuleCategory.fusion


section Dominant
universe v u w
open CategoryTheory.MonoidalOpposite
variable {k : Type*} [Field k] [IsAlgClosed k] {V : Type u} [Category.{v} V] [FusionCategory k V]
  {B : Type*} [Category* B] [FusionCategory k B]

example (F : V ⥤ B) [F.Monoidal] [F.Additive] [F.Linear k] (dom : IsDominant F)
    (h : fusionGlobalFPDim (C := V) k = fusionGlobalFPDim (C := B) k) : F.IsEquivalence :=
  (isEquivalence_iff_globalFPDim_of_dominant k F dom).mpr h

variable [CharZero k] {N : Type w} [Category.{v} N] [Abelian N] [Linear k N]
  [MonoidalLeftAction V N] [LinearModuleCategory V N k] [FiniteAbelianCategory k N]
  [Nonempty (SimpleClass N)] (ss : ∀ n : N, IsFiniteSemisimple n)
  (irr : IsIndecomposableSemisimpleAction (C := V) (M := N))

include ss irr in
example (E : LinearBraidedEquivalence k (Center B) (Center V))
    (F : Bᴹᵒᵖ ⥤ DualModuleCategory V N k) [F.Monoidal] [F.Additive] [F.Linear k] (dom : IsDominant F) :
    AreCategoricallyMoritaEquivalent.{w,v} k V B :=
  morita_of_centerEquivalence_of_dominant k ss irr E.equiv F dom
end Dominant

#print axioms CatLib.DualModuleCategory.globalFPDim
#print axioms CatLib.isEquivalence_iff_globalFPDim_of_dominant
#print axioms CatLib.morita_of_centerEquivalence_of_dominant


section CanonicalTensor
variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [Category* B] [FusionCategory k B]
attribute [local instance] FusionCenter.centerRigid

example (X Y : B) : letI := RightModules.negativeMonoidal (FusionCenter.canonicalAlgebra k B).X
    let K := (FusionCenter.canonicalAlgebraModules k B).toFunctor
    K.obj X ⊗ K.obj Y ≅ K.obj (X ⊗ Y) := by
  letI := RightModules.negativeMonoidal (FusionCenter.canonicalAlgebra k B).X
  letI := FusionCenter.canonicalAlgebraModulesMonoidal k B
  exact Functor.Monoidal.μIso _ X Y
end CanonicalTensor

#print axioms CatLib.FusionCenter.canonicalAlgebraModulesMonoidal
#print axioms CatLib.FusionCenter.transportedAlgebraModulesMonoidal
#print axioms CatLib.HaveEquivalentCenters.exists_lagrangian_tensorEquivalence


section UnderlyingModules
variable {k : Type*} [Field k] {V : Type*} [Category* V] [FusionCategory k V]

example (A : V) [MonObj A] : LinearModuleCategory V (RightModules A) k := inferInstance

example (A : Mon (Center V)) (h : IsSeparableAlgebraObject A.X) :
    IsExactModuleAction V (RightModules ((Center.forget V).mapMon.obj A).X) :=
  FusionCenter.exactAction_underlyingAlgebra k A h
end UnderlyingModules

#print axioms CatLib.FusionCenter.transportedUnderlying_modules

section Orbit
variable {k : Type*} [Field k] {V N : Type*} [Category* V] [FusionCategory k V]
  [Category* N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
  [MonoidalLeftAction V N] [LinearModuleCategory V N k]
  (hs : ∀ n : N, IsFiniteSemisimple n) (s : SimpleClass N)

example : letI (_i : SimpleClass N) : Projective _i.rep := projective_of_semisimple hs _
    letI := simpleActionOrbit.action (C := V) hs s
    let T := simpleActionOrbit.Component (C := V) s
    FiniteAbelianCategory k T ∧ LinearModuleCategory V T k ∧
      Nonempty (SimpleClass T) ∧ IsIndecomposableSemisimpleAction (C := V) (M := T) := by
  let (i : SimpleClass N) : Projective i.rep := projective_of_semisimple hs _
  exact ⟨simpleSupport.finiteAbelian _ k hs, simpleActionOrbit.linearModuleCategory k hs s,
    simpleActionOrbit.nonempty_simples s, simpleActionOrbit.indecomposable hs s⟩
end Orbit

#print axioms CatLib.simpleActionOrbit.indecomposable
#print axioms CatLib.FusionCenter.transportedUnderlying_nonempty_simples
#print axioms CatLib.DualModuleCategory.exists_retract_centralTranslation
#print axioms CatLib.DualModuleCategory.dominant_of_centralTranslations

section BimoduleComposition
variable {k : Type*} [Field k] {V : Type*} [Category* V] [FusionCategory k V] (A : Mon V)

example : (tensorByBimodule.bimoduleEquivalence k A A).functor.Monoidal := inferInstance

example (P Q : Bimod A A) (m : RightModules A.X) :
    (tensorByBimodule Q).obj ((tensorByBimodule P).obj m) ≅ (tensorByBimodule (P.tensorBimod Q)).obj m :=
  tensorByBimodule.compositionApp P Q m
end BimoduleComposition

#print axioms CatLib.Bimodule.mapMonoidal
#print axioms CatLib.tensorByBimodule.exactRepresentationMonoidal
#print axioms CatLib.FusionCenter.transportedBimoduleFunctorMonoidal

section CenterCriterion
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {V : Type u} [Category.{v} V] [FusionCategory k V] {B : Type*} [Category* B] [FusionCategory k B]

example (h : HaveEquivalentCenters k V B) : AreCategoricallyMoritaEquivalent.{max u v,v} k V B :=
  categoricallyMoritaEquivalent_iff_equivalentCenters.mpr h

example (E : LinearBraidedEquivalence k (Center B) (Center V)) :
    AreCategoricallyMoritaEquivalent.{max u v,v} k V B := E.moritaOfCenters
end CenterCriterion

#print axioms CatLib.LinearBraidedEquivalence.moritaOfCenters
#print axioms CatLib.categoricallyMoritaEquivalent_iff_equivalentCenters

section Interfaces
universe u v
variable {k : Type*} [Field k] {V D : Type*} [Category* V] [Category* D]
  [FusionCategory k V] [FusionCategory k D]

example (M N : InvertibleBimoduleRepresentative.{u,v} k V D)
    (e : BimoduleCategoryEquivalence V D M.val.carrier N.val.carrier) :
    InvertibleBimoduleClass.of M = InvertibleBimoduleClass.of N :=
  (InvertibleBimoduleClass.of_eq_iff M N).2 ⟨e⟩

example (M : FiniteSemisimpleBimoduleCategory.{u,v} k V D)
    (N : FiniteSemisimpleBimoduleCategory.{u,v} k D V)
    (p : InverseBimoduleCategories.{v,u} k V D M.carrier N.carrier) :
    InvertibleBimoduleClass k D V :=
  InvertibleBimoduleClass.ofInversePair N M ⟨p.right, p.left⟩
end Interfaces

#print axioms CatLib.InvertibleBimoduleClass.of_eq_iff
#print axioms CatLib.InvertibleBimoduleClass.regular

section RightUnit
variable {k : Type*} [Field k] {V D : Type*} [Category* V] [Category* D]
  [FusionCategory k V] [FusionCategory k D] (M : FiniteSemisimpleBimoduleCategory k V D)

example (m : M.carrier) (Y : D) :
    M.regularRightProduct.tensor.obj.toFunctor.obj (m,Y) = MonoidalRightAction.actionObj m Y := rfl
end RightUnit

#print axioms CatLib.FiniteSemisimpleBimoduleCategory.regularRightProduct

section ProductOfFunctors
open MonoidalOpposite
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
universe u v
variable {k : Type*} [Field k] {D M N : Type*} {P : Type u}
  [Category* D] [MonoidalCategory D] [Category* M] [Category* N] [Category.{v} P]
  [MonoidalRightAction D M] [MonoidalLeftAction D N] [Abelian M] [Abelian N] [Abelian P]
  [Linear k M] [Linear k N] [Linear k P]
  (T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := P) k)
  (F : RightExactModuleFunctor Dᴹᵒᵖ M M k) (G : RightExactModuleFunctor D N N k)

example (m : M) (n : N) :
    ((T.moduleFunctorProduct T).obj (F,G)).obj.obj (T.tensor.obj.toFunctor.obj (m,n)) ≅
    T.tensor.obj.toFunctor.obj (F.obj.toFunctor.obj m,G.obj.toFunctor.obj n) :=
  T.mapModuleFunctorsApp T F G m n
end ProductOfFunctors

#print axioms CatLib.RelativeDeligneTensorProduct.moduleFunctorProduct
#print axioms CatLib.RelativeDeligneTensorProduct.mapModuleFunctorsIso
#print axioms CatLib.RelativeDeligneTensorProduct.moduleFunctorProduct_map_app

section SemisimpleProduct
universe u v w s t
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {V : Type u} [Category.{v} V] [FusionCategory k V]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M] [MonoidalRightAction V M]
  [∀ m : M, (MonoidalRightAction.actionLeft V m).Additive] [∀ m : M, (MonoidalRightAction.actionLeft V m).Linear k]
  [∀ X : V, (MonoidalRightAction.actionRight M X).Linear k]
  {N : Type s} [Category.{t} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
  [MonoidalLeftAction V N] [LinearModuleCategory V N k]
  {P : Type (max s t)} [Category.{t} P] [Abelian P] [Linear k P]
  (T : RelativeDeligneTensorProduct.{t,max s t} (C := V) (M := M) (N := N) (P := P) k)

example (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n) (p : P) :
    IsFiniteSemisimple p := (T.finiteSemisimple k sM sN).2 p

example (A : Mon V) (sA : ∀ m : RightModules A.X, IsFiniteSemisimple m) :
    IsSeparableAlgebraObject A.X := (RightModules.separable_iff_semisimple k A).2 sA
end SemisimpleProduct

#print axioms CatLib.RightModules.separable_iff_semisimple
#print axioms CatLib.RelativeDeligneTensorProduct.finiteSemisimple
