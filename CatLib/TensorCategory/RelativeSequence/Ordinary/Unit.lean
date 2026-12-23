/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:35:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiberDual.Equivalence
public import CatLib.TensorCategory.ExactSequence.Induced
public import CatLib.TensorCategory.ExactSequence.Centrality.Trivial
public import CatLib.TensorCategory.Factorization.RegularFunctor

/-! # The ordinary kernel module and the trivial factorization -/

@[expose] public section
noncomputable section
namespace CatLib.TensorExactSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {A B C : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {F : B ⥤ C} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] (s : TensorExactSequence i F)

def vectors : FiniteFiberFunctor k A := by
  let := s.fiberMonoidal k
  exact (show FiberFunctor k A from ⟨fiber k (i := i) (F := F),s.isFiber k⟩).toFinite

namespace Ordinary
variable (C)

local instance idTensor : IsTensorFunctor k (𝟭 C) where
  exactSeq _ h := h.map_of_exact _

local notation "T" => tensorKernel (𝟭 C)
local notation "J" => (T).ι
local instance sub : (tensorKernel (𝟭 C)).IsMonoidal :=
  (TensorFunctor.kernel k (𝟭 C)).isMonoidal

local instance finite : FiniteTensorCategory k (tensorKernel (𝟭 C)).FullSubcategory :=
  (TensorFunctor.kernel k (𝟭 C)).finiteTensorCategory k

local instance inc : IsTensorFunctor k (tensorKernel (𝟭 C)).ι :=
  (TensorFunctor.kernel k (𝟭 C)).isTensorFunctor_inclusion k

omit [IsAlgClosed k] in
include k in
theorem units : TensorExactSequence (J) (𝟭 C) :=
  of_kernel ((IsNormalTensorFunctor.iff_left k (Adjunction.id (C := C))).mpr
    IsSumOfTensorUnits.unit) fun X => ⟨X,𝟙 X,inferInstance⟩

omit [IsAlgClosed k] in
theorem factors : FiniteFactorization.Exact (k := k) (J) (𝟭 C) where
  disjoint _ a _ := ((units k C).kernel _).mp a
  exact _ _ Q _ _ := projective_tensor_left _ Q
  generate s := ⟨𝟙_ (T).FullSubcategory,s.rep,_,(λ_ s.rep).inv,𝟙 _,inferInstance,inferInstance⟩

local notation "E" => (units k C).vectors k

omit [IsAlgClosed k] in
theorem equivalence : (E).F.IsEquivalence := by
  let L := (E).F
  have all (X : (T).FullSubcategory) : IsSumOfTensorUnits X := by
    obtain ⟨n,⟨e⟩⟩ := X.property
    let V := fun _ : Fin n => 𝟙_ (T).FullSubcategory
    exact ⟨n,⟨(J).preimageIso (e ≪≫ ((J).mapBiproduct V).symm)⟩⟩
  let : L.Full := ⟨fun {X Y} => by
    apply (all X).matrix L (all Y)
    intro f
    let e := Functor.Monoidal.εIso L
    obtain ⟨r,hr⟩ := (IsTensorCategory.unit_scalars (k := k) (C := FGModuleCat k)).surjective
      (End.of (e.hom ≫ f ≫ e.inv))
    refine ⟨r • 𝟙 _,?_⟩
    rw [L.map_smul,L.map_id]
    apply (cancel_epi e.hom).mp
    apply (cancel_mono e.inv).mp
    rw [Linear.comp_smul,Category.comp_id,Linear.smul_comp,e.hom_inv_id,Category.assoc]
    exact congrArg End.asHom hr⟩
  let : L.EssSurj := ⟨fun W => by
    obtain ⟨n,V,s,⟨e⟩⟩ := FiniteVectorSpaces.semisimple k W
    let (i : Fin n) : Simple (V i) := s i
    let v (i : Fin n) := (Functor.Monoidal.εIso L).symm ≪≫
      (FiniteVectorSpaces.line_iso_simple k (V i)).some
    exact ⟨_,⟨L.mapBiproduct (fun _ : Fin n => 𝟙_ _) ≪≫ biproduct.mapIso v ≪≫ e.symm⟩⟩⟩
  exact ({} : L.IsEquivalence)

end Ordinary
end CatLib.TensorExactSequence
