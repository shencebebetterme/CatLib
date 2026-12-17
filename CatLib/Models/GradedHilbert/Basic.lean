/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Category
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Hilbert bases on finite complex graded spaces

The chosen homogeneous bases specify inner products. Every graded linear
map is a morphism, and taking the adjoint conjugate-transposes its blocks.
The maximum of their operator norms satisfies the C*-identity.
-/

@[expose] public section
noncomputable section
open CategoryTheory CatLib
open CatLib.FusionChannels
open scoped Matrix Matrix.Norms.L2Operator NNReal
namespace CatLib

/-- A graded vector space with a distinguished finite orthonormal basis in each degree. -/
structure GradedHilbert (I : Type) where
  obj : GradedVec ℂ I
  index : I → Type
  finiteIndex (a : I) : Fintype (index a)
  basis (a : I) : Module.Basis (index a) ℂ (Fiber obj a)

namespace GradedHilbert
attribute [instance] finiteIndex
variable {I : Type}

local instance (X : GradedHilbert I) (a : I) : DecidableEq (X.index a) := Classical.decEq _

instance : Category (GradedHilbert I) :=
  inferInstanceAs (Category (InducedCategory _ (obj (I := I))))
instance : Preadditive (GradedHilbert I) :=
  inferInstanceAs (Preadditive (InducedCategory _ (obj (I := I))))
instance : Linear ℂ (GradedHilbert I) :=
  inferInstanceAs (Linear ℂ (InducedCategory _ (obj (I := I))))

/-- Forget the Hilbert bases. All degree-preserving linear maps are allowed. -/
abbrev forget : GradedHilbert I ⥤ GradedVec ℂ I := inducedFunctor obj

instance : (forget (I := I)).Faithful := (fullyFaithfulInducedFunctor _).faithful
instance : (forget (I := I)).Full := (fullyFaithfulInducedFunctor _).full

/-- Every finite-dimensional graded vector space admits homogeneous Hilbert bases. -/
def ofGraded (V : GradedVec ℂ I) : GradedHilbert I where
  obj := V
  index a := Fin (Module.finrank ℂ (Fiber V a))
  finiteIndex _ := inferInstance
  basis a := Module.finBasis ℂ (Fiber V a)

instance : (forget (I := I)).EssSurj where
  mem_essImage V := ⟨ofGraded V, ⟨Iso.refl _⟩⟩

instance : (forget (I := I)).IsEquivalence := {}

/-- Forgetting the bases is an equivalence of the underlying complex linear categories. -/
def equivalence : GradedHilbert I ≌ GradedVec ℂ I := forget.asEquivalence

variable {X Y Z : GradedHilbert I}

open scoped Classical in
/-- The matrix on one homogeneous component, with target index first. -/
def block (f : X ⟶ Y) (a : I) : Matrix (Y.index a) (X.index a) ℂ :=
  LinearMap.toMatrix (X.basis a) (Y.basis a) (component (forget.map f) a)

theorem block_apply (f : X ⟶ Y) (a : I) (i : Y.index a) (j : X.index a) :
    block f a i j = (Y.basis a).repr (component (forget.map f) a (X.basis a j)) i :=
  LinearMap.toMatrix_apply _ _ _ _ _

theorem block_ext {f g : X ⟶ Y} (h : ∀ a, block f a = block g a) : f = g :=
  forget.map_injective (hom_ext fun a => (LinearMap.toMatrix _ _).injective (h a))

/-- The entire space of graded morphisms consists of independent rectangular
matrix blocks. In particular each Hom is a finite-dimensional Banach space
in its block operator norm when the set of grades is finite. -/
def blockEquiv (X Y : GradedHilbert I) :
    (X ⟶ Y) ≃ₗ[ℂ] (∀ a, Matrix (Y.index a) (X.index a) ℂ) where
  toFun f := block f
  invFun F := InducedCategory.homMk (hom fun a => Matrix.toLin (X.basis a) (Y.basis a) (F a))
  left_inv _ := block_ext fun _ => LinearMap.toMatrix_toLin _ _ _
  right_inv _ := funext fun _ => LinearMap.toMatrix_toLin _ _ _
  map_add' _ _ := funext fun _ => map_add (LinearMap.toMatrix _ _) _ _
  map_smul' _ _ := funext fun _ => map_smul (LinearMap.toMatrix _ _) _ _

open scoped Classical in
/-- The Hilbert adjoint of a graded linear map. -/
def dagger (f : X ⟶ Y) : Y ⟶ X :=
  InducedCategory.homMk (hom fun a => Matrix.toLin (Y.basis a) (X.basis a) (block f a)ᴴ)

@[simp] theorem block_dagger (f : X ⟶ Y) (a : I) : block (dagger f) a = (block f a)ᴴ := by
  classical
  exact LinearMap.toMatrix_toLin _ _ _

theorem block_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : I) : block (f ≫ g) a = block g a * block f a := by
  classical
  exact LinearMap.toMatrix_comp _ _ _ _ _

open scoped Classical in
@[simp] theorem block_id (a : I) : block (𝟙 X) a = 1 := LinearMap.toMatrix_id _

@[simp] theorem dagger_id (X : GradedHilbert I) : dagger (𝟙 X) = 𝟙 X := by
  classical
  apply block_ext
  simp

@[simp] theorem dagger_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    dagger (f ≫ g) = dagger g ≫ dagger f := by
  apply block_ext
  simp [block_comp]

@[simp] theorem dagger_dagger (f : X ⟶ Y) : dagger (dagger f) = f :=
  block_ext fun _ => by simp

@[simp] theorem block_add (f g : X ⟶ Y) (a : I) : block (f + g) a = block f a + block g a := by
  classical
  exact map_add (LinearMap.toMatrix _ _) _ _

@[simp] theorem block_zero (a : I) : block (0 : X ⟶ Y) a = 0 := by
  classical
  exact map_zero (LinearMap.toMatrix _ _)

@[simp] theorem block_smul (r : ℂ) (f : X ⟶ Y) (a : I) : block (r • f) a = r • block f a := by
  classical
  exact map_smul (LinearMap.toMatrix _ _) _ _

@[simp] theorem dagger_add (f g : X ⟶ Y) : dagger (f + g) = dagger f + dagger g :=
  block_ext fun _ => by simp

@[simp] theorem dagger_smul (r : ℂ) (f : X ⟶ Y) : dagger (r • f) = star r • dagger f :=
  block_ext fun _ => by simp

variable [Fintype I]

/-- The largest operator norm of a homogeneous block. -/
def opNorm (f : X ⟶ Y) : ℝ≥0 := Finset.univ.sup fun i => ‖block f i‖₊

/-- The abstract Hom norm is exactly the norm on the finite product of blocks. -/
theorem opNorm_eq_pi (f : X ⟶ Y) : opNorm f = ‖blockEquiv X Y f‖₊ := rfl

theorem opNorm_eq_zero {f : X ⟶ Y} : opNorm f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply block_ext
    intro i
    rw [block_zero]
    apply nnnorm_eq_zero.mp
    refine le_antisymm ?_ (by positivity)
    exact (Finset.le_sup (f := fun i => ‖block f i‖₊) (Finset.mem_univ i)).trans h.le
  · rintro rfl
    simp [opNorm]

theorem opNorm_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) : opNorm (f ≫ g) ≤ opNorm g * opNorm f := by
  classical
  apply Finset.sup_le
  intro i _
  rw [block_comp]
  exact (Matrix.l2_opNNNorm_mul _ _).trans (mul_le_mul'
    (Finset.le_sup (f := fun j => ‖block g j‖₊) (Finset.mem_univ i))
    (Finset.le_sup (f := fun j => ‖block f j‖₊) (Finset.mem_univ i)))

@[simp] theorem opNorm_dagger (f : X ⟶ Y) : opNorm (dagger f) = opNorm f := by
  classical
  simp [opNorm, Matrix.l2_opNNNorm_conjTranspose]

/-- The C*-identity on arbitrary graded morphisms, including rectangular blocks. -/
theorem opNorm_comp_dagger (f : X ⟶ Y) : opNorm (f ≫ dagger f) = opNorm f ^ 2 := by
  classical
  simp only [opNorm, block_comp, block_dagger, Matrix.l2_opNNNorm_conjTranspose_mul_self, ← sq]
  exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (· ^ 2 : ℝ≥0 → ℝ≥0)
    (fun _ _ h => pow_le_pow_left' h 2) (by simp)).symm

end GradedHilbert
end CatLib
