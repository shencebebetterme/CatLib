module

public import CatLib.FusionCategory.Grothendieck.FusionRules
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Multiplication of fusion matrices -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical

namespace CatLib

universe u v w
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Projection onto each summand identifies morphisms from `Z` into a finite
biproduct with families of morphisms from `Z` into the individual `V i`. -/
def homBiproductLinearEquiv {n : ℕ} (Z : C) (V : Fin n → C) :
    (Z ⟶ ⨁ V) ≃ₗ[k] ((i : Fin n) → Z ⟶ V i) where
  toFun f i := f ≫ biproduct.π V i
  invFun f := biproduct.lift f
  left_inv f := by ext i; simp
  right_inv f := by funext i; simp
  map_add' f g := by funext i; simp
  map_smul' r f := by funext i; simp

/-- If `e` decomposes `A` as a biproduct of `V`, additivity of `F` decomposes
its image. Taking Hom out of `Z` and counting dimensions therefore adds the summand dimensions. -/
theorem hom_finrank_map_of_decomposition [LocallyFinite k C] {A : C} {n : ℕ}
    {V : Fin n → C} (e : A ≅ ⨁ V) (F : C ⥤ C) [F.Additive] (Z : C) :
    Module.finrank k (Z ⟶ F.obj A) = ∑ i, Module.finrank k (Z ⟶ F.obj (V i)) := by
  let e' := F.mapIso e ≪≫ F.mapBiproduct V
  exact ((Linear.homCongr k (Iso.refl Z) e').trans
    (homBiproductLinearEquiv k Z (F.obj ∘ V))).finrank_eq.trans (Module.finrank_pi_fintype k)

variable [IsAlgClosed k] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
variable [Fintype (SimpleClass C)]

section Multifusion
variable [IsMultifusionCategory k C]

/-- In a semisimple category, an additive functor acts on multiplicity vectors by
its values on simples. The coefficient of `i` in `A` is the dimension of the maps
from `i.rep` to `A`; Schur's lemma counts the summands of that class. -/
theorem hom_finrank_map_eq_sum_simples (F : C ⥤ C) [F.Additive] (Z A : C) :
    Module.finrank k (Z ⟶ F.obj A) =
    ∑ i : SimpleClass C, Module.finrank k (i.rep ⟶ A) * Module.finrank k (Z ⟶ F.obj i.rep) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) A
  let (j : Fin n) : Simple (V j) := hV j
  have counts (i : SimpleClass C) :
      Module.finrank k (i.rep ⟶ A) = ∑ j, if i = SimpleClass.of (V j) then 1 else 0 := by
    refine (hom_finrank_map_of_decomposition k e (𝟭 C) i.rep).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    change Module.finrank k (i.rep ⟶ V j) = _
    rw [finrank_hom_simple_simple k, ← SimpleClass.of_eq_iff, SimpleClass.of_rep]
  rw [hom_finrank_map_of_decomposition k e F Z]
  simp_rw [counts, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (Linear.homCongr k (Iso.refl Z) (F.mapIso (SimpleClass.repOfIso (V j))).symm).finrank_eq

/-- In column convention the matrix for `X ⊗ Y` is the product of the two
fusion matrices. The categorical associator identifies the two Hom spaces, and
decomposing `Y ⊗ j` into simples gives the usual matrix product. -/
theorem fusionMatrix_tensor (X Y : C) :
    fusionMatrix k (X ⊗ Y) = fusionMatrix k X * fusionMatrix k Y := by
  ext i j
  change Module.finrank k (i.rep ⟶ (X ⊗ Y) ⊗ j.rep) = _
  rw [(Linear.homCongr k (Iso.refl i.rep) (α_ X Y j.rep)).finrank_eq]
  change Module.finrank k (i.rep ⟶ (tensorLeft X).obj (Y ⊗ j.rep)) = _
  rw [hom_finrank_map_eq_sum_simples]
  simp only [Matrix.mul_apply, fusionMatrix, fusionMultiplicity]
  exact Finset.sum_congr rfl fun l _ ↦ Nat.mul_comm _ _

/-- Relative to the simple-object matrices, tensoring `X` and `Y` has the nonnegative
structure constants `dim Hom(i,X ⊗ Y)`. This equality is in an associative matrix algebra. -/
theorem fusionMatrix_mul_eq_sum (X Y : C) :
    fusionMatrix k X * fusionMatrix k Y =
    ∑ l : SimpleClass C, fusionMultiplicity k X Y l.rep • fusionMatrix k l.rep := by
  rw [← fusionMatrix_tensor]
  ext i j
  change Module.finrank k (i.rep ⟶ (tensorRight j.rep).obj (X ⊗ Y)) = _
  rw [hom_finrank_map_eq_sum_simples]
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.smul_apply, nsmul_eq_mul]
  rfl

/-- The matrix of left multiplication by the simple class `i`, now with integral
entries so its signed combinations model virtual objects. -/
def simpleFusionMatrix (i : SimpleClass C) : Matrix (SimpleClass C) (SimpleClass C) ℤ :=
  (Nat.castRingHom ℤ).mapMatrix (fusionMatrix k i.rep)

/-- The product of two simple integral matrices has coefficients given by the
natural-number multiplicities of their tensor product. -/
theorem simpleFusionMatrix_mul (i j : SimpleClass C) :
    simpleFusionMatrix k i * simpleFusionMatrix k j =
      ∑ l : SimpleClass C, (fusionMultiplicity k i.rep j.rep l.rep : ℤ) • simpleFusionMatrix k l := by
  simpa only [simpleFusionMatrix, map_mul, map_sum, map_nsmul, natCast_zsmul]
    using congrArg (Nat.castRingHom ℤ).mapMatrix (fusionMatrix_mul_eq_sum k i.rep j.rep)

/-- The vector of the tensor unit counts its simple summands in each degree.
It may have several nonzero coordinates in a multifusion category. -/
def tensorUnitMultiplicity (i : SimpleClass C) : ℕ := Module.finrank k (i.rep ⟶ 𝟙_ C)

/-- The regular matrix of an object is the linear combination of the simple
matrices weighted by the multiplicities of its simple summands. -/
theorem fusionMatrix_eq_sum (A : C) : fusionMatrix k A =
    ∑ i : SimpleClass C, Module.finrank k (i.rep ⟶ A) • fusionMatrix k i.rep := by
  have h := fusionMatrix_mul_eq_sum k (𝟙_ C) A
  rw [fusionMatrix_unit, one_mul] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [show fusionMultiplicity k (𝟙_ C) A i.rep = Module.finrank k (i.rep ⟶ A) from
    (Linear.homCongr k (Iso.refl _) (λ_ A)).finrank_eq]

/-- Decomposing the unit expresses the identity matrix as a nonnegative integral
combination of the simple matrices. -/
theorem simpleFusionMatrix_sum_unit :
    ∑ i : SimpleClass C, (tensorUnitMultiplicity k i : ℤ) • simpleFusionMatrix k i = 1 := by
  have h := congrArg (Nat.castRingHom ℤ).mapMatrix (fusionMatrix_eq_sum k (𝟙_ C))
  rw [fusionMatrix_unit] at h
  simpa only [tensorUnitMultiplicity, simpleFusionMatrix, map_one, map_sum, map_nsmul,
    natCast_zsmul] using h.symm

/-- The `r`th component of the result of applying the matrix to the full unit
vector. On left multiplication by an object this reads the multiplicity of `r`. -/
def fusionUnitEvaluation (r : SimpleClass C) : Matrix (SimpleClass C) (SimpleClass C) ℤ →ₗ[ℤ] ℤ :=
  ∑ j, (tensorUnitMultiplicity k j : ℤ) • Matrix.entryLinearMap ℤ ℤ r j

/-- Left multiplication by the simple `i` sends the entire unit vector to the
coordinate vector supported at `i`, including when the unit has several summands. -/
theorem fusionUnitEvaluation_simple (i r : SimpleClass C) :
    fusionUnitEvaluation k r (simpleFusionMatrix k i) = if r = i then 1 else 0 := by
  have eq : (if r = i then 1 else 0 : ℕ) =
      ∑ j : SimpleClass C, tensorUnitMultiplicity k j * fusionMatrix k i.rep r j :=
    (simpleClass_hom_finrank k r i).symm.trans
      ((Linear.homCongr k (Iso.refl r.rep) (ρ_ i.rep)).finrank_eq.symm.trans
        (hom_finrank_map_eq_sum_simples k (tensorLeft i.rep) r.rep (𝟙_ C)))
  simp only [fusionUnitEvaluation, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.entryLinearMap_apply, zsmul_eq_mul, Int.cast_id]
  change ∑ j : SimpleClass C, (tensorUnitMultiplicity k j : ℤ) * (fusionMatrix k i.rep r j : ℤ) = _
  split_ifs at * <;> exact_mod_cast eq.symm

/-- The full unit vector separates the simple matrices: applying the regular action
to it reads off every coefficient of a virtual linear combination. -/
theorem simpleFusionMatrix_linearIndependent :
    LinearIndependent ℤ (simpleFusionMatrix (C := C) k) := by
  rw [Fintype.linearIndependent_iff]
  intro a h i
  have hc := congrArg (fusionUnitEvaluation k i) h
  simpa only [map_sum, map_smul, map_zero, fusionUnitEvaluation_simple, smul_ite,
    zsmul_one, Int.cast_id, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hc

/-- The integral span of left multiplication by simples is closed under products
and contains the identity. Its underlying ring realizes the associative multiplication
on the free abelian group of simple classes. -/
def fusionMatrixAlgebra : Subalgebra ℤ (Matrix (SimpleClass C) (SimpleClass C) ℤ) := by
  let S := Submodule.span ℤ (Set.range (simpleFusionMatrix (C := C) k))
  have basic (i : SimpleClass C) : simpleFusionMatrix k i ∈ S :=
    Submodule.subset_span (Set.mem_range_self i)
  have unit_mem : (1 : Matrix (SimpleClass C) (SimpleClass C) ℤ) ∈ S := by
    rw [← simpleFusionMatrix_sum_unit k]
    exact S.sum_mem fun i _ ↦ S.smul_mem _ (basic i)
  refine S.toSubalgebra unit_mem ?_
  intro x y hx hy
  apply Submodule.span_induction₂ (p := fun x y _ _ ↦ x * y ∈ S) _ _ _ _ _ _ _ hx hy
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    rw [simpleFusionMatrix_mul]
    exact S.sum_mem fun l _ ↦ S.smul_mem _ (basic l)
  · intro y _
    simp [S]
  · intro x _
    simp [S]
  · intro x y z _ _ _ hx hy
    simpa only [add_mul] using S.add_mem hx hy
  · intro x y z _ _ _ hy hz
    simpa only [mul_add] using S.add_mem hy hz
  · intro r x y _ _ h
    simpa only [smul_mul_assoc] using S.smul_mem r h
  · intro r x y _ _ h
    simpa only [mul_smul_comm] using S.smul_mem r h

/-- The distinguished integral basis of the matrix algebra is indexed by
isomorphism classes of simple objects. -/
def fusionClassBasis : Module.Basis (SimpleClass C) ℤ (fusionMatrixAlgebra (C := C) k) :=
  Module.Basis.span (simpleFusionMatrix_linearIndependent k)

/-- As a matrix, the basis vector of `i` is left tensoring with its representative. -/
@[simp] theorem fusionClassBasis_val (i : SimpleClass C) :
    ((fusionClassBasis k i : fusionMatrixAlgebra k) : Matrix _ _ ℤ) = simpleFusionMatrix k i :=
  Module.Basis.coe_span_apply _ i

/-- Tensor multiplicities are the coefficients of basis multiplication in the integral ring. -/
theorem fusionClassBasis_mul (i j : SimpleClass C) :
    fusionClassBasis k i * fusionClassBasis k j =
    ∑ l : SimpleClass C, (fusionMultiplicity k i.rep j.rep l.rep : ℤ) • fusionClassBasis k l := by
  apply Subtype.ext
  let A := fusionMatrixAlgebra (C := C) k
  have h (x : A) : (x : Matrix _ _ ℤ) = A.val x := rfl
  rw [h, h, map_mul, map_sum]
  simp only [map_zsmul]
  have basis_val (l : SimpleClass C) : A.val (fusionClassBasis k l) = simpleFusionMatrix k l :=
    fusionClassBasis_val k l
  simpa only [basis_val] using (simpleFusionMatrix_mul k i j)

/-- The `l`-coordinate of the product of simple basis vectors is the dimension
of the morphisms from its representative to the tensor product. -/
theorem fusionClassBasis_mul_coeff (i j l : SimpleClass C) :
    (fusionClassBasis k).repr (fusionClassBasis k i * fusionClassBasis k j) l =
    (fusionMultiplicity k i.rep j.rep l.rep : ℤ) := by
  rw [fusionClassBasis_mul]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finset.sum_apply',
    Finsupp.smul_apply, Finsupp.single_apply, smul_ite, smul_zero, zsmul_one,
    Int.cast_id, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The basis expansion of the identity is the decomposition of the tensor unit,
which may be a sum of several simple objects. -/
theorem fusionClassBasis_one_eq_sum : (1 : fusionMatrixAlgebra (C := C) k) =
    ∑ i : SimpleClass C, (tensorUnitMultiplicity k i : ℤ) • fusionClassBasis k i := by
  apply Subtype.ext
  let A := fusionMatrixAlgebra (C := C) k
  have h (x : A) : (x : Matrix _ _ ℤ) = A.val x := rfl
  rw [h, h, map_one, map_sum]
  simp only [map_zsmul]
  have basis_val (l : SimpleClass C) : A.val (fusionClassBasis k l) = simpleFusionMatrix k l :=
    fusionClassBasis_val k l
  simpa only [basis_val] using (simpleFusionMatrix_sum_unit (C := C) k).symm

/-- The coefficient of basis vector `i` in the identity counts copies of `i` in the tensor unit. -/
theorem fusionClassBasis_one_coeff (i : SimpleClass C) :
    (fusionClassBasis k).repr 1 i = (tensorUnitMultiplicity k i : ℤ) := by
  rw [fusionClassBasis_one_eq_sum]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finset.sum_apply',
    Finsupp.smul_apply, Finsupp.single_apply, smul_ite, smul_zero, zsmul_one,
    Int.cast_id, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Over an algebraically closed field the simple classes in a multifusion category
give a positive integral basis; the unit coordinates are its simple multiplicities. -/
def fusionPositiveBasis : PositiveBasis (SimpleClass C) (fusionMatrixAlgebra (C := C) k) where
  basis := fusionClassBasis k
  mul_nonneg i j l := fusionClassBasis_mul_coeff k i j l ▸ Int.natCast_nonneg _
  one_nonneg i := fusionClassBasis_one_coeff k i ▸ Int.natCast_nonneg _

end Multifusion

variable [IsFusionCategory k C]

/-- The isomorphism class of the simple tensor unit of `C`. -/
def fusionUnitClass : SimpleClass C :=
  @SimpleClass.of _ _ _ (𝟙_ C) (FusionCategory.simpleUnit k)

/-- The representative of the unit class is isomorphic to the specified tensor unit. -/
def fusionUnitClassRepIso : (fusionUnitClass (C := C) k).rep ≅ 𝟙_ C :=
  @SimpleClass.repOfIso _ _ _ (𝟙_ C) (FusionCategory.simpleUnit k)

/-- Acting on the unit, a simple class `i` has multiplicity one at `i` and zero
in all other rows. This unit column recovers coefficients of every virtual class. -/
theorem simpleFusionMatrix_unitColumn (i r : SimpleClass C) :
    simpleFusionMatrix k i r (fusionUnitClass (C := C) k) = if r = i then 1 else 0 := by
  let e := whiskerLeftIso i.rep (fusionUnitClassRepIso (C := C) k) ≪≫ ρ_ i.rep
  change (Module.finrank k (r.rep ⟶ i.rep ⊗ (fusionUnitClass (C := C) k).rep) : ℤ) = _
  rw [(Linear.homCongr k (Iso.refl r.rep) e).finrank_eq, simpleClass_hom_finrank k]
  split <;> rfl

/-- Left multiplication by the isomorphism class of the tensor unit is the identity. -/
theorem simpleFusionMatrix_unit : simpleFusionMatrix k (fusionUnitClass (C := C) k) = 1 := by
  ext r j
  let e := whiskerRightIso (fusionUnitClassRepIso (C := C) k) j.rep ≪≫ λ_ j.rep
  change (Module.finrank k (r.rep ⟶ (fusionUnitClass (C := C) k).rep ⊗ j.rep) : ℤ) = _
  rw [(Linear.homCongr k (Iso.refl r.rep) e).finrank_eq, simpleClass_hom_finrank k, Matrix.one_apply]
  split <;> rfl

/-- The unit basis vector of the regular matrix algebra is its multiplicative identity. -/
theorem fusionClassBasis_unit : fusionClassBasis k (fusionUnitClass (C := C) k) = 1 := by
  apply Subtype.ext
  simpa only [fusionClassBasis_val, Subalgebra.coe_one] using (simpleFusionMatrix_unit (C := C) k)

end CatLib
