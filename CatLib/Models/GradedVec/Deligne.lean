/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 17:49:48 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import CatLib.Models.GradedVec.Finiteness
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Deligne products of categories of finite-dimensional graded spaces

Degrees in the two factors vary independently. The homogeneous piece at
`(i,j)` of an exterior product is the tensor product of the pieces at `i` and `j`.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace CatLib.GradedVec
universe u
variable {k I J : Type u} [Field k]

/-- A graded linear map is precisely a family of maps of the homogeneous pieces. -/
def homComponents (X Y : GradedVec k I) :
    (X ⟶ Y) ≃ₗ[k] ∀ i : I, (eval k i).obj X →ₗ[k] (eval k i).obj Y where
  toFun f i := ((eval k i).map f).hom
  invFun g := ObjectProperty.homMk (Discrete.natTrans fun i => ModuleCat.ofHom (g i.as))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The exterior tensor of two graded spaces, graded by pairs. -/
def exteriorObj (X : GradedVec k I) (Y : GradedVec k J) : GradedVec k (I × J) := by
  let V (p : I × J) := ModuleCat.of k ((eval k p.1).obj X ⊗[k] (eval k p.2).obj Y)
  refine ⟨Discrete.functor V, (X.property.1.prod Y.property.1).subset ?_, fun p => ?_⟩
  · rintro ⟨i,j⟩ h
    have nz : Nontrivial ((eval k i).obj X ⊗[k] (eval k j).obj Y) := h
    constructor
    · by_contra hi
      have : Subsingleton ((eval k i).obj X) := not_nontrivial_iff_subsingleton.mp hi
      exact (not_nontrivial_iff_subsingleton.mpr (inferInstance : Subsingleton ((eval k i).obj X ⊗[k] (eval k j).obj Y))) nz
    · by_contra hj
      have : Subsingleton ((eval k j).obj Y) := not_nontrivial_iff_subsingleton.mp hj
      exact (not_nontrivial_iff_subsingleton.mpr (inferInstance : Subsingleton ((eval k i).obj X ⊗[k] (eval k j).obj Y))) nz
  · let : Module.Finite k ((eval k p.1).obj X) := X.property.2 _
    let : Module.Finite k ((eval k p.2).obj Y) := Y.property.2 _
    exact inferInstanceAs (Module.Finite k ((eval k p.1).obj X ⊗[k] (eval k p.2).obj Y))

variable [Finite I] [Finite J]
local notation "PairObj" =>
  LinearTensorProduct k (GradedVec k I) (GradedVec k J)

/-- For finite grading sets the canonical Hom map on exterior products is a linear equivalence. -/
def exteriorHom (X Y : PairObj) :
    LinearTensorProduct.Hom X Y ≃ₗ[k] (exteriorObj X.left X.right ⟶ exteriorObj Y.left Y.right) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let (i : I) : Module.Finite k ((eval k i).obj X.left) := X.left.property.2 _
  let (j : J) : Module.Finite k ((eval k j).obj X.right) := X.right.property.2 _
  let U (i : I) := (eval k i).obj X.left →ₗ[k] (eval k i).obj Y.left
  let V (j : J) := (eval k j).obj X.right →ₗ[k] (eval k j).obj Y.right
  let W (i : I) (j : J) := (eval k i).obj X.left ⊗[k] (eval k j).obj X.right →ₗ[k]
    (eval k i).obj Y.left ⊗[k] (eval k j).obj Y.right
  let uncurry : (∀ i j, W i j) ≃ₗ[k] ∀ p : I × J, W p.1 p.2 :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun f i j => f (i,j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact TensorProduct.congr (homComponents X.left Y.left) (homComponents X.right Y.right) ≪≫ₗ
    TensorProduct.piLeft k _ U ≪≫ₗ
    (LinearEquiv.piCongrRight fun i => TensorProduct.piRight k k (U i) V ≪≫ₗ
      .piCongrRight fun j => homTensorHomEquiv k ((eval k i).obj X.left) ((eval k j).obj X.right)
        ((eval k i).obj Y.left) ((eval k j).obj Y.right)) ≪≫ₗ
    uncurry ≪≫ₗ (homComponents (exteriorObj X.left X.right) (exteriorObj Y.left Y.right)).symm

theorem exteriorHom_tmul {X Y : PairObj} (f : X.left ⟶ Y.left) (g : X.right ⟶ Y.right)
    (p : I × J) :
    ((eval k p).map (exteriorHom X Y (f ⊗ₜ[k] g))).hom =
      TensorProduct.map ((eval k p.1).map f).hom ((eval k p.2).map g).hom := rfl

/-- The fully faithful linear functor on pure exterior products of graded spaces. -/
def exteriorEmbedding : PairObj ⥤ GradedVec k (I × J) where
  obj X := exteriorObj X.left X.right
  map {X Y} := exteriorHom X Y
  map_id X := by
    apply (homComponents _ _).injective
    funext p
    exact TensorProduct.map_id (R := k) (M := (eval k p.1).obj X.left) (N := (eval k p.2).obj X.right)
  map_comp {X Y Z} f g := by
    change exteriorHom X Z (LinearTensorProduct.composition X Y Z f g) =
      exteriorHom X Y f ≫ exteriorHom Y Z g
    induction f using TensorProduct.inductionOn with
    | add f f' hf hf' => simp [hf, hf']
    | tmul a b =>
      induction g using TensorProduct.inductionOn with
      | add g g' hg hg' => simp only [map_add, Preadditive.comp_add, hg, hg']
      | tmul c d =>
        rw [LinearTensorProduct.composition_tmul]
        apply (homComponents _ _).injective
        funext p
        exact TensorProduct.map_comp ((eval k p.1).map c).hom ((eval k p.2).map d).hom
          ((eval k p.1).map a).hom ((eval k p.2).map b).hom

instance : (exteriorEmbedding (k := k) (I := I) (J := J)).Additive where
  map_add {X Y} := (exteriorHom X Y).map_add _ _

instance : (exteriorEmbedding (k := k) (I := I) (J := J)).Linear k where
  map_smul {X Y} f r := (exteriorHom X Y).map_smul r f

/-- The embedding of pure exterior products identifies their entire Hom spaces. -/
def fullyFaithfulExteriorEmbedding : (exteriorEmbedding (k := k) (I := I) (J := J)).FullyFaithful where
  preimage {X Y} := (exteriorHom X Y).symm
  map_preimage {X Y} := (exteriorHom X Y).apply_symm_apply
  preimage_map {X Y} := (exteriorHom X Y).symm_apply_apply

/-- Tensoring two homogeneous lines gives the line in the corresponding bidegree. -/
def exteriorLineIso (i : I) (j : J) : exteriorObj (line k i) (line k j) ≅ line k (i,j) := by
  apply ObjectProperty.isoMk
  apply Discrete.natIso
  rintro ⟨p⟩
  by_cases h : (i,j) = p
  · subst p
    exact ((TensorProduct.congr (lineSelf k i).toLinearEquiv (lineSelf k j).toLinearEquiv ≪≫ₗ
      TensorProduct.lid k k).toModuleIso) ≪≫ (lineSelf k (i,j)).symm
  · have := line_off k h
    have : Subsingleton ((eval k p.1).obj (line k i) ⊗[k] (eval k p.2).obj (line k j)) := by
      by_cases hi : i = p.1
      · have := line_off k (show j ≠ p.2 from fun hj => h (Prod.ext hi hj))
        infer_instance
      · have := line_off k hi
        infer_instance
    exact (LinearEquiv.ofSubsingleton (R := k)
      ((eval k p.1).obj (line k i) ⊗[k] (eval k p.2).obj (line k j))
      ((eval k p).obj (line k (i,j)))).toModuleIso

attribute [local instance] Abelian.hasFiniteBiproducts

/-- For finite sets of degrees the product-graded spaces realize the Deligne product,
over an arbitrary field. A homogeneous basis supplies the finite sums of pure tensors. -/
def deligneTensorProduct :
    DeligneTensorProduct.{u,u+1} k (GradedVec k I) (GradedVec k J) (GradedVec k (I × J)) := by
  let E := exteriorEmbedding (k := k) (I := I) (J := J)
  apply DeligneTensorProduct.ofSemisimpleGenerators k E fullyFaithfulExteriorEmbedding
  intro V
  let := Fintype.ofFinite (BasisIndex k V)
  let e := (Fintype.equivFin (BasisIndex k V)).symm
  let s (a : Fin _) : PairObj := ⟨line k (e a).1.1, line k (e a).1.2⟩
  refine ⟨_, s, ⟨?_⟩⟩
  exact biproduct.mapIso (f := fun a => E.obj (s a)) (fun a => exteriorLineIso (e a).1.1 (e a).1.2) ≪≫
    (homogeneousBasisIso k V e).symm

end CatLib.GradedVec
