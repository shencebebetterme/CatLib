/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:53:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InvariantLocalization
public import CatLib.CategoryTheory.Semisimple.SupportedFunctor
public import CatLib.CategoryTheory.Abelian.FiniteOpposite
public import CatLib.FusionCategory.Center.Semisimplicity

/-! # Representing the fiber of the braid coinvariants

At a closed point the column spaces form a finite-dimensional additive
linear presheaf. Split semisimplicity represents this presheaf by an
object of the original category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory Limits Opposite
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe v
variable {C : Type*} [Category.{v} C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) (m : Ideal (InvariantAlgebra X)) [m.IsMaximal]
    {U V W : C}
local notation "R" => InvariantAlgebra X
local notation "F" => fun Y => ColumnFiber X Y m

/-- Precomposition on the residue multiplicity spaces. -/
def fiberMap (g : U ⟶ V) : (F) V →ₗ[ℂ] (F) U :=
  (LinearMap.baseChange (R ⧸ m) (precomp X g)).restrictScalars ℂ

section
omit [m.IsMaximal]
theorem fiberMap_mk (g : U ⟶ V) (y : ColumnModule X V) :
    fiberMap X m g (toColumnFiber X V m y) = toColumnFiber X U m (precomp X g y) :=
  LinearMap.baseChange_tmul _ _ _

theorem fiberMap_id (x : (F) U) : fiberMap X m (𝟙 U) x = x := by
  obtain ⟨y, rfl⟩ := toColumnFiber_surjective X U m x
  rw [fiberMap_mk]
  congr 1
  ext n
  simp

theorem fiberMap_comp (g : U ⟶ V) (h : V ⟶ W) (x : (F) W) :
    fiberMap X m (g ≫ h) x = fiberMap X m g (fiberMap X m h x) := by
  obtain ⟨y, rfl⟩ := toColumnFiber_surjective X W m x
  rw [fiberMap_mk, fiberMap_mk, fiberMap_mk]
  congr 1
  ext n
  simp

theorem fiberMap_add (g h : U ⟶ V) (x : (F) V) :
    fiberMap X m (g + h) x = fiberMap X m g x + fiberMap X m h x := by
  obtain ⟨y, rfl⟩ := toColumnFiber_surjective X V m x
  rw [fiberMap_mk, fiberMap_mk, fiberMap_mk, ← map_add]
  congr 1
  ext n
  simp [Preadditive.add_comp]

end

theorem fiberMap_smul (c : ℂ) (g : U ⟶ V) (x : (F) V) :
    fiberMap X m (c • g) x = c • fiberMap X m g x := by
  obtain ⟨y, rfl⟩ := toColumnFiber_surjective X V m x
  rw [fiberMap_mk, fiberMap_mk]
  conv_rhs => rw [← show evaluation X m (algebraMap ℂ R c) = c from (evaluation X m).commutes c, ← toColumnFiber_smul]
  congr 1
  let := scalarTower_columns X U
  rw [IsScalarTower.algebraMap_smul]
  ext n
  change (c • g) ≫ y n = c • (g ≫ y n)
  rw [Linear.smul_comp]

/-- The contravariant linear functor of fiber multiplicities. -/
def fiberPresheaf : Cᵒᵖ ⥤ ModuleCat.{v} ℂ where
  obj Y := ModuleCat.of ℂ (ColumnFiber X Y.unop m)
  map g := ModuleCat.ofHom (fiberMap X m g.unop)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext (fiberMap_id X m))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext (fiberMap_comp X m _ _))

instance : (fiberPresheaf X m).Additive where
  map_add {_ _} g h := ModuleCat.hom_ext (LinearMap.ext (fiberMap_add X m g.unop h.unop))

instance : (fiberPresheaf X m).Linear ℂ where
  map_smul {_ _} g c := ModuleCat.hom_ext (LinearMap.ext (fiberMap_smul X m c g.unop))

/-- The fiber is an object of C even if no finite stage of the graded
algebra maps onto it on its own. -/
theorem exists_fiber :
    ∃ A : C, ∃ e : ∀ U : C, (U ⟶ A) ≃ₗ[ℂ] ColumnFiber X U m,
      ∀ {U V : C} (g : U ⟶ V) (f : V ⟶ A), e U (g ≫ f) = fiberMap X m g (e V f) := by
  let := FiniteAbelianCategory.op ℂ (C := C)
  let : Finite (SimpleClass Cᵒᵖ) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass Cᵒᵖ)
  let (Y : Cᵒᵖ) : FiniteDimensional ℂ ((fiberPresheaf X m).obj Y) :=
    finite_columnFiber X Y.unop m
  have inj (Y : Cᵒᵖ) : Injective Y := by
    let := FusionCategory.projective ℂ Y.unop
    exact inferInstanceAs (Injective (op Y.unop))
  have ss (Y : Cᵒᵖ) := FusionCenter.semisimple_of_injectives inj
    (LocallyFinite.finite_length (k := ℂ) Y)
  obtain ⟨T, ⟨i⟩⟩ := Semisimple.corepresentable_of_finiteSupport ℂ
    (split_of_isAlgClosed Cᵒᵖ ℂ) ss (fiberPresheaf X m) Finset.univ (by simp)
  let opHom (U : C) : (U ⟶ T.unop) ≃ₗ[ℂ] (T ⟶ op U) :=
    { toFun := Quiver.Hom.op
      invFun := Quiver.Hom.unop
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨T.unop, fun U => (opHom U).trans (i.app (op U)).toLinearEquiv, ?_⟩
  intro U V g f
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (i.hom.naturality g.op)) f.op

end CatLib.Frobenius.BraidCoinvariants
