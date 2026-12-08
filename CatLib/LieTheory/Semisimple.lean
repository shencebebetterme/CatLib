module

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.CartanExists
public import Mathlib.Algebra.Lie.Cochain
public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Data.Matrix.Basis

/-! # Semisimple Lie algebras and diagonal weights -/

@[expose] public section

namespace CatLib.LieTheory

open LieAlgebra
open scoped TensorProduct

/-- For a finite-dimensional Lie algebra `L` over the characteristic-zero field `K`,
semisimplicity is equivalent to nondegeneracy of its Killing form. -/
theorem semisimple_iff_killing_nondegenerate (K L : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    IsSemisimple K L ↔ (killingForm K L).Nondegenerate := by
  constructor
  · intro h
    exact IsKilling.killingForm_nondegenerate K L
  · intro h
    have : IsKilling K L := by
      constructor
      apply LieSubmodule.toSubmodule_injective
      exact (LieIdeal.coe_killingCompl_top K L).trans h.ker_eq_bot
    infer_instance

/-- Extending the ground field from `K` to `A` preserves and reflects nondegeneracy
of the bilinear form `B` on the finite-dimensional space `V`. -/
theorem nondegenerate_baseChange_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Type*) [Field A] [Algebra K A] (B : LinearMap.BilinForm K V) :
    (B.baseChange A).Nondegenerate ↔ B.Nondegenerate := by
  classical
  let b := Module.finBasis K V
  let bA := Algebra.TensorProduct.basis A b
  have gram : (B.baseChange A).toMatrix bA = (B.toMatrix b).map (algebraMap K A) := by
    ext i j
    simp [bA, LinearMap.BilinForm.toMatrix_apply, Algebra.smul_def]
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bA,
    LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b, gram]
  change ((algebraMap K A).mapMatrix (B.toMatrix b)).det ≠ 0 ↔ _
  rw [← RingHom.map_det]
  simp

/-- The scalar extension of the finite-dimensional characteristic-zero Lie algebra `L`
to the field `A` is semisimple precisely when `L` is. Take ℝ and ℂ for Kirillov 6.1. -/
theorem semisimple_baseChange_iff (K A L : Type*) [Field K] [Field A] [Algebra K A]
    [CharZero K] [CharZero A] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    IsSemisimple A (A ⊗[K] L) ↔ IsSemisimple K L := by
  rw [semisimple_iff_killing_nondegenerate, semisimple_iff_killing_nondegenerate]
  change (LieModule.traceForm A (A ⊗[K] L) (A ⊗[K] L)).Nondegenerate ↔ _
  rw [LieModule.traceForm_baseChange, nondegenerate_baseChange_iff]

/-- An ideal `I` of a finite-dimensional semisimple Lie algebra `L` over a
characteristic-zero field `K` is semisimple with its own Lie bracket. -/
theorem semisimple_ideal {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [IsSemisimple K L] (I : LieIdeal K L) :
    IsSemisimple K I := by
  rw [semisimple_iff_killing_nondegenerate, I.killingForm_eq]
  apply (killingForm K L).nondegenerate_restrict_of_disjoint_orthogonal
    (LieModule.traceForm_isSymm K L L).isRefl
  exact (LieSubmodule.disjoint_toSubmodule.mpr I.isCompl_killingCompl.disjoint)

/-- Inclusion of a complementary ideal `J` followed by passage to the quotient
by `I` is an isomorphism of Lie algebras. -/
noncomputable def complementEquivQuotient {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (I J : LieIdeal K L) (h : IsCompl I J) : J ≃ₗ⁅K⁆ (L ⧸ I) where
  __ := (I.toSubmodule.quotientEquivOfIsCompl J.toSubmodule
    (LieSubmodule.isCompl_toSubmodule.mpr h)).symm
  map_lie' := rfl

/-- The quotient by an ideal `I` of a finite-dimensional semisimple Lie algebra
in characteristic zero is semisimple, via the complementary Killing-orthogonal ideal. -/
theorem semisimple_quotient {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [IsSemisimple K L] (I : LieIdeal K L) :
    IsSemisimple K (L ⧸ I) := by
  have := semisimple_ideal I.killingCompl
  have := (complementEquivQuotient I I.killingCompl I.isCompl_killingCompl).isKilling
  infer_instance

/-- In Kirillov 6.20, complete reducibility means that every Lie submodule of the
finite-dimensional representation `V` of `L` admits an invariant complement. -/
def HasInvariantComplements (K L V : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] : Prop :=
  ∀ W : LieSubmodule K L V, ∃ W' : LieSubmodule K L V, IsCompl W W'

/-- The first cohomology of `L` with coefficients in `V` vanishes precisely when
every one-cocycle is a coboundary. The coboundary of `v` takes `x` to `⁅x, v⁆`. -/
def FirstCohomologyVanishes (K L V : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] : Prop :=
  ∀ f : L →ₗ[K] V, LieModule.Cohomology.d₁₂ K L V f = 0 →
    ∃ v : V, ∀ x : L, f x = ⁅x, v⁆

/-- For a semisimple Lie algebra `L` over `R`, the ideal generated by its commutators is all of `L`. -/
theorem semisimple_commutator_eq_top (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [IsSemisimple R L] : ⁅(⊤ : LieIdeal R L), (⊤ : LieIdeal R L)⁆ = ⊤ := by
  apply top_unique
  rw [← IsSemisimple.sSup_atoms_eq_top (R := R) (L := L)]
  apply sSup_le
  intro I hI
  have hperfect := lie_eq_self_of_isAtom_of_nonabelian I hI
    (IsSemisimple.non_abelian_of_isAtom I hI)
  calc
    I = ⁅I, I⁆ := hperfect.symm
    _ ≤ _ := LieSubmodule.mono_lie (le_sSup hI) (le_sSup hI)

/-- `H` is toral when it is abelian and the adjoint action of each of its elements
on the ambient algebra `L` is semisimple. -/
def IsToral {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (H : LieSubalgebra K L) : Prop :=
  IsLieAbelian H ∧ ∀ x ∈ H, (ad K L x).IsSemisimple

section RegularElements

open LieSubalgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- A regular `x` attains the least possible Engel-subalgebra dimension. Over an
infinite field this makes its Engel subalgebra a Cartan subalgebra of `L`. -/
theorem regular_engel_isCartan [Infinite K] {x : L} (hx : IsRegular K x) :
    (engel K x).IsCartanSubalgebra := by
  refine ⟨?_, normalizer_engel K x⟩
  apply isNilpotent_of_forall_le_engel
  let E : {engel K z | z ∈ engel K x} := ⟨_, x, self_mem_engel K x, rfl⟩
  have hmin : IsMin E := by
    rintro ⟨_, y, _, rfl⟩ hy
    have hdim : Module.finrank K (engel K x) ≤ Module.finrank K (engel K y) := by
      rw [(isRegular_iff_finrank_engel_eq_rank K x).mp hx]
      exact rank_le_finrank_engel K y
    exact (LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hy hdim)).ge
  have hbot := engel_isBot_of_isMin
    (Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp ‹Infinite K›)) (engel K x) E le_rfl hmin
  intro y hy
  exact hbot ⟨_, y, hy, rfl⟩

variable [CharZero K] [IsAlgClosed K] [IsSemisimple K L]

/-- In a nonzero split semisimple algebra over the algebraically closed field `K`,
a nonzero member of a Cartan subalgebra has semisimple adjoint action. -/
theorem exists_nonzero_ad_semisimple [Nontrivial L] :
    ∃ x : L, x ≠ 0 ∧ (ad K L x).IsSemisimple := by
  obtain ⟨z, hz⟩ := exists_isCartanSubalgebra_engel K L
  obtain ⟨x, hx⟩ := exists_ne (0 : engel K z)
  exact ⟨x, fun h ↦ hx (Subtype.ext h),
    IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra x.property⟩

/-- With regularity defined by algebraic multiplicity of zero in `ad x`, every regular
element `x` has semisimple adjoint action. -/
theorem regular_ad_semisimple {x : L} (hx : IsRegular K x) : (ad K L x).IsSemisimple := by
  have := regular_engel_isCartan hx
  exact IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (self_mem_engel K x)

/-- For regular `x`, the Engel subalgebra is precisely the centralizer of `x`. -/
theorem regular_mem_engel_iff {x y : L} (hx : IsRegular K x) :
    y ∈ engel K x ↔ ⁅x, y⁆ = 0 := by
  change y ∈ (ad K L x).maxGenEigenspace 0 ↔ _
  rw [(regular_ad_semisimple hx).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
  simp

/-- The unique Cartan subalgebra containing a regular element `x` is its centralizer. -/
theorem regular_existsUnique_cartan {x : L} (hx : IsRegular K x) :
    ∃! H : LieSubalgebra K L, H.IsCartanSubalgebra ∧ x ∈ H := by
  have := regular_engel_isCartan hx
  refine ⟨engel K x, ⟨inferInstance, self_mem_engel K x⟩, ?_⟩
  rintro H ⟨hH, hxH⟩
  have hle : H ≤ engel K x := by
    intro y hy
    apply (regular_mem_engel_iff hx).mpr
    exact congrArg Subtype.val (trivial_lie_zero H H ⟨x, hxH⟩ ⟨y, hy⟩)
  apply le_antisymm hle
  intro y hy
  rw [← IsCartanSubalgebra.self_normalizing (H := H)]
  apply (H.mem_normalizer_iff y).mpr
  intro z hz
  have hbr : ⁅y, z⁆ = 0 :=
    congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨y, hy⟩ ⟨z, hle hz⟩)
  rw [hbr]
  exact H.zero_mem

end RegularElements

/-- For a diagonal matrix with diagonal `d`, the matrix unit in row `i`,
column `j` is an eigenvector of the bracket with eigenvalue `d i - d j`. -/
theorem diagonal_lie_matrixUnit {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]
    (d : n → K) (i j : n) :
    ⁅Matrix.diagonal d, Matrix.single i j (1 : K)⁆ = (d i - d j) • Matrix.single i j 1 := by
  ext a b
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, Matrix.single_apply]
  split_ifs with h <;> simp_all [smul_eq_mul]

/-- If the diagonal entries `d` are pairwise distinct, the matrices `X` centralizing
the diagonal matrix are precisely the diagonal matrices. -/
theorem centralizes_diagonal_iff {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (d : n → K) (hd : Function.Injective d) (X : Matrix n n K) :
    ⁅Matrix.diagonal d, X⁆ = 0 ↔ ∀ i j, i ≠ j → X i j = 0 := by
  constructor
  · intro h i j hij
    have entry := congrFun (congrFun h i) j
    change (Matrix.diagonal d * X - X * Matrix.diagonal d) i j = 0 at entry
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at entry
    rw [mul_comm (X i j), ← sub_mul, mul_eq_zero] at entry
    exact entry.resolve_left (sub_ne_zero.mpr (hd.ne hij))
  · intro h
    ext i j
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.zero_apply]
    by_cases hij : i = j
    · subst j
      rw [mul_comm, sub_self]
    · simp [h i j hij]

end CatLib.LieTheory
