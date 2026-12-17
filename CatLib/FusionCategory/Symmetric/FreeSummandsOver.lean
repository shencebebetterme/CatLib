/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:57:16 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.EvenRetract
public import CatLib.TensorCategory.Module.RightModuleActionLinear
public import CatLib.FusionCategory.LagrangianTransport

/-! # Splitting off free summands in a symmetric fusion category

Only the dimension of the given object must be positive. Trivialize
its even part inside the Tannakian neutral subcategory. Transport that
free module along the full inclusion, then take a complement to any
requested number of the resulting unit summands.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open Functor.LaxMonoidal Functor.Monoidal
open scoped CategoryTheory.Obj Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

/-- Transport of modules along a tensor functor preserves free modules. -/
def RightModules.freeMapIso {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (A : C) [MonObj A] (Y : C) :
    (rightModuleMonad (F.obj A)).free.obj (F.obj Y) ≅
      (RightModules.mapAlgebra F A).obj ((rightModuleMonad A).free.obj Y) :=
  Monad.Algebra.isoMk (μIso F Y A) (by
    change μ F Y A ▷ F.obj A ≫ μ F (Y ⊗ A) A ≫
        F.map ((α_ Y A A).hom ≫ Y ◁ MonObj.mul) =
      ((α_ (F.obj Y) (F.obj A) (F.obj A)).hom ≫ F.obj Y ◁ (μ F A A ≫ F.map MonObj.mul)) ≫ μ F Y A
    rw [F.map_comp, Functor.LaxMonoidal.associativity_assoc,
      whiskerLeft_comp, Category.assoc, Category.assoc, μ_natural_right])

/-- A split inclusion has a complement given by its cokernel. -/
theorem exists_complement_of_retraction {C : Type*} [Category* C] [Abelian C]
    {X Y : C} (i : Y ⟶ X) (r : X ⟶ Y) (e : i ≫ r = 𝟙 Y) :
    ∃ Z : C, Nonempty (X ≅ Y ⊞ Z) := by
  have : IsSplitMono i := IsSplitMono.mk' ⟨r,e⟩
  exact ⟨cokernel i, ⟨biprod.uniqueUpToIso _ _
    (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel i))⟩⟩

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
  [SymmetricCategory C] [SymmetricCategory D]

/-- Trivialization in a full Tannakian subcategory gives free summands
in the ambient category for every object containing the chosen retract. -/
theorem IsTannakian.split_retract (h : IsTannakian k C) (F : C ⥤ D)
    [F.Braided] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)
    (Y : C) (X : D) (i : F.obj Y ⟶ X) (r : X ⟶ F.obj Y) (ir : i ≫ r = 𝟙 _)
    {n m : ℕ} (dim : symmetricDimension k Y = n) (le : m ≤ n) :
    ∃ (A : D) (_ : MonObj A) (_ : IsConnectedEtaleAlgebraObject k A) (N : RightModules A),
      Nonempty ((rightModuleMonad A).free.obj X ≅
        (⨁ fun _ : Fin m => (rightModuleMonad A).free.obj (𝟙_ D)) ⊞ N) := by
  obtain ⟨A,alg,et,free⟩ := h.exists_trivializingAlgebra k
  let := et.1.1
  let := RightModules.fusion k A et
  obtain ⟨d,rank,⟨e⟩⟩ := free Y
  have eq : d = n := by exact_mod_cast rank.symm.trans dim
  subst d
  let T := (rightModuleMonad A).free
  let S := (rightModuleMonad (F.obj A)).free
  let M := RightModules.mapAlgebra F A
  let unit : M.obj (𝟙_ (RightModules A)) ≅ S.obj (𝟙_ D) :=
    M.mapIso (εIso T) ≪≫ (RightModules.freeMapIso F A _).symm ≪≫ S.mapIso (εIso F).symm
  let copies := fun _ : Fin n => 𝟙_ (RightModules A)
  let t : S.obj (F.obj Y) ≅ (⨁ fun _ : Fin m => S.obj (𝟙_ D)) ⊞
      (⨁ fun _ : Fin (n-m) => S.obj (𝟙_ D)) :=
    RightModules.freeMapIso F A Y ≪≫ M.mapIso e ≪≫ M.mapBiproduct copies ≪≫
      biproduct.mapIso (fun _ => unit) ≪≫ splitFinCopies _ le
  refine ⟨F.obj A,inferInstance,et.map F ff,?_⟩
  refine exists_complement_of_retraction (biprod.inl ≫ t.inv ≫ S.map i)
    (S.map r ≫ t.hom ≫ biprod.fst) ?_
  simp only [Category.assoc, ← S.map_comp_assoc, ir, S.map_id, Category.id_comp,
    Iso.inv_hom_id_assoc]
  exact biprod.inl_fst

/-- EGNO 9.10.9. The algebra can be chosen connected étale in C itself.
No positivity assumption on the ambient symmetric category is needed. -/
theorem exists_free_summands_of_dimension (X : C) {d m : ℕ}
    (dim : symmetricDimension k X = d) (le : m ≤ d) :
    ∃ (A : C) (_ : MonObj A) (_ : IsConnectedEtaleAlgebraObject k A) (N : RightModules A),
      Nonempty ((rightModuleMonad A).free.obj X ≅
        (⨁ fun _ : Fin m => (rightModuleMonad A).free.obj (𝟙_ C)) ⊞ N) := by
  let := SimpleClass.fintype k C
  obtain ⟨p,hp⟩ := exists_positive_symmetry_over k C
  obtain ⟨Y,i,r,n,ir,hy,hn,bound⟩ := p.even_retract k hp X dim
  let S := (p.grading k).neutralClasses
  let V : S.Category := ⟨Y,hy⟩
  refine (p.neutral_isTannakian_over k hp).split_retract k S.property.ι
    S.property.fullyFaithfulι V X i r ir ?_ (le.trans bound)
  rw [← symmetricDimension_map k S.property.ι V]
  exact hn

end CatLib
