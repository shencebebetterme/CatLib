/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:28:06 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.GroundBasis

/-! # Lifting ground-field matrices to actual arrows over the base -/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.GroundBasis

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
open FieldExtension
set_option backward.isDefEq.respectTransparency false
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {C : Type*} [Category* C] [MonoidalCategory C]
    {F : C ⥤ ModuleCat.{u} K} [F.Monoidal] {z : TensorAut F} (D : GroundBasis k F z)

local notation "E" => ModuleCat.extendScalars (algebraMap k K)

section

variable {V W : ModuleCat.{u} k} {V' W' : ModuleCat.{u} K}
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A rational matrix in compatible bases determines an arrow over `k`. -/
theorem lift_of_matrix (b : Basis m k V) (c : Basis n k W)
    (x : Basis m K V') (y : Basis n K W') (u : (E).obj V ≅ V') (v : (E).obj W ≅ W')
    (hu : ∀ i, u.hom (vector (algebraMap k K) V (b i)) = x i)
    (hv : ∀ i, v.hom (vector (algebraMap k K) W (c i)) = y i)
    (f : V' ⟶ W') (h : DefinedOver k (LinearMap.toMatrix x y f.hom)) :
    ∃ a : V ⟶ W, (E).map a ≫ v.hom = u.hom ≫ f := by
  choose M hM using h
  let A := Matrix.of M
  let a : V ⟶ W := ModuleCat.ofHom (Matrix.toLin b c A)
  have U : LinearMap.toMatrix (FieldExtension.basis (algebraMap k K) b) x u.hom.hom = 1 := by
    ext i j
    rw [LinearMap.toMatrix_apply,FieldExtension.basis_apply]
    erw [hu]
    simp [Matrix.one_apply,Finsupp.single_apply,eq_comm]
  have Vh : LinearMap.toMatrix (FieldExtension.basis (algebraMap k K) c) y v.hom.hom = 1 := by
    ext i j
    rw [LinearMap.toMatrix_apply,FieldExtension.basis_apply]
    erw [hv]
    simp [Matrix.one_apply,Finsupp.single_apply,eq_comm]
  refine ⟨a,ModuleCat.hom_ext ?_⟩
  apply (LinearMap.toMatrix (FieldExtension.basis (algebraMap k K) b) y).injective
  rw [ModuleCat.hom_comp,ModuleCat.hom_comp,LinearMap.toMatrix_comp _
    (FieldExtension.basis (algebraMap k K) c),LinearMap.toMatrix_comp _ x,
    U,Vh,Matrix.mul_one,Matrix.one_mul,map_matrix]
  have e : LinearMap.toMatrix b c a.hom = A := (LinearMap.toMatrix b c).apply_symm_apply _
  rw [e]
  exact Matrix.ext fun i j => (hM i j).symm

end

/-- The descended fiber is the coordinate space on the chosen basis. -/
def space (X : C) : ModuleCat.{u} k := ModuleCat.of k (Fin (D.d X) → k)

def coord (X : C) : Basis (Fin (D.d X)) k (D.space X) := Pi.basisFun k _

/-- Extension of the coordinate space recovers the original fiber. -/
def identify (X : C) : (E).obj (D.space X) ≅ F.obj X :=
  ((FieldExtension.basis (algebraMap k K) (D.coord X)).equiv (D.basis X)
    (Equiv.refl _)).toModuleIso

theorem identify_apply (X : C) (i : Fin (D.d X)) :
    (D.identify X).hom (vector (algebraMap k K) (D.space X) (D.coord X i)) = D.basis X i := by
  rw [← FieldExtension.basis_apply]
  exact Basis.equiv_apply _ _ _ _

theorem lift_map {X Y : C} (f : X ⟶ Y) :
    ∃ a : D.space X ⟶ D.space Y, (E).map a ≫ (D.identify Y).hom =
      (D.identify X).hom ≫ F.map f :=
  lift_of_matrix (D.coord X) (D.coord Y) _ _ _ _ (D.identify_apply X)
    (D.identify_apply Y) _ (D.map f)

theorem lift_parity (X : C) :
    ∃ a : D.space X ⟶ D.space X, (E).map a ≫ (D.identify X).hom =
      (D.identify X).hom ≫ z.asIso.hom.hom.app X :=
  lift_of_matrix (D.coord X) (D.coord X) _ _ _ _ (D.identify_apply X)
    (D.identify_apply X) _ (D.parity X)

set_option maxHeartbeats 500000 in
/-- The unit map also descends. -/
theorem lift_unit :
    ∃ a : 𝟙_ (ModuleCat.{u} k) ⟶ D.space (𝟙_ C),
      ε E ≫ (E).map a ≫ (D.identify (𝟙_ C)).hom = ε F := by
  have h (i : Unit) : (Functor.Monoidal.εIso E).symm.hom
      (vector (algebraMap k K) (𝟙_ _) (Basis.singleton Unit k i)) =
        Basis.singleton Unit K i := by
    rw [Basis.singleton_apply,Basis.singleton_apply]
    exact (Functor.Monoidal.εIso E).toLinearEquiv.symm_apply_apply 1
  obtain ⟨a,ha⟩ := lift_of_matrix (V := 𝟙_ (ModuleCat.{u} k)) (V' := 𝟙_ (ModuleCat.{u} K))
    (W := D.space (𝟙_ C)) (W' := F.obj (𝟙_ C)) (Basis.singleton Unit k) (D.coord (𝟙_ C))
    (Basis.singleton Unit K) (D.basis (𝟙_ C)) (Functor.Monoidal.εIso E).symm (D.identify (𝟙_ C)) h
    (D.identify_apply _) (ε F) D.unit
  refine ⟨a,?_⟩
  rw [ha]
  exact Functor.Monoidal.ε_η_assoc _ _

set_option maxHeartbeats 500000 in
/-- Lift the tensorator by working with product bases on its domain. -/
theorem lift_tensor (X Y : C) :
    ∃ a : D.space X ⊗ D.space Y ⟶ D.space (X ⊗ Y),
      μ E (D.space X) (D.space Y) ≫ (E).map a ≫ (D.identify (X ⊗ Y)).hom =
        ((D.identify X).hom ⊗ₘ (D.identify Y).hom) ≫ μ F X Y := by
  let j := (Functor.Monoidal.μIso E (D.space X) (D.space Y)).symm ≪≫
    (D.identify X ⊗ᵢ D.identify Y)
  have h (r : Fin (D.d X) × Fin (D.d Y)) : j.hom
      (vector (algebraMap k K) (D.space X ⊗ D.space Y)
        (((D.coord X).tensorProduct (D.coord Y)) r)) =
      ((D.basis X).tensorProduct (D.basis Y)) r := by
    rcases r with ⟨i,l⟩
    rw [Basis.tensorProduct_apply,Basis.tensorProduct_apply]
    change (D.identify X).hom (vector (algebraMap k K) _ (D.coord X i)) ⊗ₜ[K]
        (D.identify Y).hom (vector (algebraMap k K) _ (D.coord Y l)) = _
    rw [identify_apply,identify_apply]
  obtain ⟨a,ha⟩ := lift_of_matrix (V := D.space X ⊗ D.space Y)
    (V' := F.obj X ⊗ F.obj Y) (W := D.space (X ⊗ Y)) (W' := F.obj (X ⊗ Y))
    ((D.coord X).tensorProduct (D.coord Y)) (D.coord (X ⊗ Y))
    ((D.basis X).tensorProduct (D.basis Y)) (D.basis (X ⊗ Y)) j (D.identify (X ⊗ Y)) h (D.identify_apply _) (μ F X Y)
    (D.tensor X Y)
  refine ⟨a,?_⟩
  rw [ha]
  change _ ≫ (δ E _ _ ≫ _) ≫ _ = _
  rw [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rfl

end CatLib.Tannaka.GroundBasis
