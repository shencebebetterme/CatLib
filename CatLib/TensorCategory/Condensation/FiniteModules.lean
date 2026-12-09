module

public import CatLib.CategoryTheory.Monoidal.LinearDescent
public import CatLib.TensorCategory.Condensation.TensorQuotient

public import CatLib.TensorCategory.Condensation.ModuleTensor
public import CatLib.TensorCategory.Module.ModuleSemisimplicity
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.TensorCategory.Semisimple.SemisimpleDuality
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities

/-! # Finiteness and the simple tensor unit after condensation

The free module on a separator detects all simple modules. Connectedness gives
the dimension of endomorphisms of the regular module by free–forgetful adjunction.
See DMNO, §3.2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

namespace MonadAlgebras
variable {C : Type*} [Category* C] [Preadditive C] (T : Monad C) [(T : C ⥤ C).Additive]
  (k : Type*) [Semiring k] [Linear k C] [(T : C ⥤ C).Linear k]

/-- Scalar multiplication on intertwiners is pointwise, `U(r • f) = r • U(f)`. -/
@[instance_reducible] def homModule (X Y : T.Algebra) : Module k (X ⟶ Y) := by
  letI : SMul k (X ⟶ Y) := ⟨fun r f => ⟨r • f.f, by
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, f.h]⟩⟩
  exact Function.Injective.module k (T.forget.mapAddHom (X := X) (Y := Y))
    T.forget.map_injective fun _ _ => rfl

instance : Linear k T.Algebra where
  homModule := homModule T k
  smul_comp _ _ _ r f g := Monad.Algebra.Hom.ext (Linear.smul_comp _ _ _ r f.f g.f)
  comp_smul _ _ _ f r g := Monad.Algebra.Hom.ext (Linear.comp_smul _ _ _ f.f r g.f)

instance : T.forget.Linear k where map_smul _ _ := rfl
instance : T.free.Additive where map_add := by intros; apply Monad.Algebra.Hom.ext; apply Functor.map_add
instance : T.free.Linear k where map_smul f r := Monad.Algebra.Hom.ext ((T : C ⥤ C).map_smul r f)

end MonadAlgebras

/-- A finite semisimple separator `G ≅ ⨁ᵢ Sᵢ` contains representatives of all
simple classes, since `Hom(G,S) ≠ 0` for every simple `S`. -/
theorem IsFiniteSemisimple.finite_simples_of_separator {C : Type*} [Category* C] [Abelian C]
    {G : C} (ss : IsFiniteSemisimple G) (sep : IsSeparator G) : Finite (SimpleClass C) := by
  classical
  obtain ⟨n, v, ⟨e⟩⟩ := ss.exists_rep_decomposition
  apply Finite.of_surjective v
  intro s
  by_contra! h
  apply id_nonzero s.rep
  apply (Preadditive.isSeparator_iff G).mp sep
  intro a
  rw [Category.comp_id]
  apply (cancel_epi e.inv).mp
  let := Abelian.hasFiniteBiproducts (C := C)
  apply biproduct.hom_ext'
  intro i
  have z : biproduct.ι _ i ≫ e.inv ≫ a = 0 := by
    by_contra nz
    let := isIso_of_hom_simple nz
    exact h i (by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso (biproduct.ι _ i ≫ e.inv ≫ a)⟩)
  simpa using z

namespace RightModules
instance (k : Type*) [Semiring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (A : C) [MonObj A] :
    ((rightModuleMonad A) : C ⥤ C).Linear k := inferInstanceAs (Functor.Linear k (tensorRight A))

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
variable (A : C) [MonObj A]

instance : LocallyFinite k (RightModules A) where
  hom_finite _ _ := FiniteDimensional.of_injective
    ((rightModuleMonad A).forget.mapLinearMap k) (rightModuleMonad A).forget.map_injective
  finite_length := FusionCenter.finiteLength_of_faithful_exact k (rightModuleMonad A).forget

/-- For separable `A`, the finite semisimple category `C_A` is finite abelian.
The free module `G ⊗ A` on a separator of `C` detects its simple objects. -/
theorem finiteAbelian_of_separable (sep : IsSeparableAlgebraObject A) :
    FiniteAbelianCategory k (RightModules A) := by
  obtain ⟨G, _, gen⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  have ss := semisimple_of_fusion k sep
  have := (ss ((rightModuleMonad A).free.obj G)).finite_simples_of_separator
    (gen.leftAdjoint_obj (rightModuleMonad A).adj)
  exact FiniteAbelianCategory.ofSemisimple k _ ss

variable [BraidedCategory C] [IsCommMonObj A]

instance (X Y : RightModules A) : Epi (Functor.LaxMonoidal.μ (rightModuleMonad A).forget X Y) := by
  rw [forget_tensorator]; infer_instance

instance : MonoidalPreadditive (RightModules A) :=
  monoidalPreadditiveOfEpiTensorators (rightModuleMonad A).forget

instance : MonoidalLinear k (RightModules A) :=
  monoidalLinearOfEpiTensorators (rightModuleMonad A).forget k

/-- Multiplication identifies the free module on the tensor unit with the regular module
by the unitor `𝟙 ⊗ A ≅ A`. -/
def freeUnitIso : (rightModuleMonad A).free.obj (𝟙_ C) ≅ 𝟙_ (RightModules A) :=
  Monad.Algebra.isoMk (λ_ A) (by
    change (λ_ A).hom ▷ A ≫ μ[A] = ((α_ _ _ _).hom ≫ _ ◁ μ[A]) ≫ (λ_ A).hom
    simp)

/-- Endomorphisms of the regular module satisfy `End_A(A) ≃ₗ[k] Hom_C(𝟙,A)`. -/
def unitEndLinearEquiv : (𝟙_ (RightModules A) ⟶ 𝟙_ (RightModules A)) ≃ₗ[k] (𝟙_ C ⟶ A) :=
  (Linear.homCongr k (freeUnitIso k A).symm (Iso.refl _)).trans
    (FusionCenter.adjointHomLinearEquiv k (rightModuleMonad A).adj _ _).symm

/-- For connected étale `A`, `dimₖ End_A(A) = 1` makes the tensor unit of `C_A` simple. -/
theorem simple_unit (h : IsConnectedEtaleAlgebraObject k A) : Simple (𝟙_ (RightModules A)) :=
  (semisimple_of_fusion k h.1.2 _).simple_of_end_finrank_one k ((unitEndLinearEquiv k A).finrank_eq.trans h.2)

end RightModules
end CatLib
