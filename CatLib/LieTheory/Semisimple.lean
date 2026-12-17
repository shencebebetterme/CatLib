/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.CartanExists
public import Mathlib.Algebra.Lie.Cochain
public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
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

/-- Any invariant bilinear form on a finite-dimensional simple Lie algebra over an
algebraically closed field of characteristic zero is proportional to its Killing form. -/
theorem invariantForm_eq_smul_killingForm {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsSimple K L]
    (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L) :
    ∃ c : K, B = c • killingForm K L := by
  let κ := killingForm K L
  have hκ : κ.Nondegenerate := IsKilling.killingForm_nondegenerate K L
  have invκ : κ.lieInvariant L := LieModule.traceForm_lieInvariant K L L
  let f := (κ.toDual hκ).symm.toLinearMap ∘ₗ B
  have : Nontrivial L := IsSimple.nontrivial K L
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let I : LieIdeal K L :=
    { toSubmodule := LinearMap.ker (B - c • κ)
      lie_mem := by
        intro x y hy
        change (B - c • κ) y = 0 at hy
        change (B - c • κ) ⁅x,y⁆ = 0
        ext z
        have eq : B y ⁅x,z⁆ - c • κ y ⁅x,z⁆ = 0 := LinearMap.congr_fun hy _
        change B ⁅x,y⁆ z - c • κ ⁅x,y⁆ z = 0
        rw [hB, invκ, smul_neg, neg_sub_neg]
        exact sub_eq_zero.mpr (sub_eq_zero.mp eq).symm }
  have mem : v ∈ I := by
    change (B - c • κ) v = 0
    ext z
    change B v z - c • κ v z = 0
    have e := congrArg (fun a ↦ κ a z) hv.apply_eq_smul
    simpa [f] using sub_eq_zero.mpr e
  have top := (IsSimple.eq_bot_or_eq_top I).resolve_left (by
    intro h
    rw [h] at mem
    exact hv.2 mem)
  refine ⟨c, ?_⟩
  ext x y
  have mx : x ∈ I := top ▸ LieSubmodule.mem_top x
  change (B - c • κ) x = 0 at mx
  exact sub_eq_zero.mp (LinearMap.congr_fun mx y)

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

/-- For a toral action the simultaneous generalized weight spaces are ordinary ones. -/
theorem genWeightSpace_eq_weightSpace_of_semisimple {K H V : Type*} [Field K]
    [LieRing H] [LieAlgebra K H] [LieRing.IsNilpotent H] [AddCommGroup V] [Module K V]
    [LieRingModule H V] [LieModule K H V] (h : ∀ x, (LieModule.toEnd K H V x).IsSemisimple)
    (χ : H → K) : LieModule.genWeightSpace V χ = LieModule.weightSpace V χ := by
  refine le_antisymm (fun v hv ↦ (LieModule.mem_weightSpace χ v).mpr fun x ↦ ?_)
    (LieModule.weightSpace_le_genWeightSpace (M := V) χ)
  have hx : v ∈ (LieModule.toEnd K H V x).maxGenEigenspace (χ x) :=
    LieModule.genWeightSpace_le_genWeightSpaceOf V x χ hv
  rwa [(h x).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    Module.End.mem_eigenspace_iff] at hx

/-- Over an algebraically closed field the ordinary weight spaces of a toral
subalgebra span the adjoint representation. -/
theorem toral_iSup_weightSpace {K L : Type*} [Field K] [IsAlgClosed K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] (H : LieSubalgebra K L) (ht : IsToral H) :
    (⨆ χ : H → K, LieModule.weightSpace L χ) = ⊤ := by
  have : IsLieAbelian H := ht.1
  have sem (x : H) : (LieModule.toEnd K H L x).IsSemisimple := ht.2 x x.property
  simpa only [genWeightSpace_eq_weightSpace_of_semisimple sem] using
    LieModule.iSup_genWeightSpace_eq_top K H L

/-- Every element of an abelian subalgebra is fixed by its adjoint action. -/
theorem mem_zeroWeightSpace_of_mem_abelian {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (H : LieSubalgebra K L) [IsLieAbelian H] (x : H) :
    (x : L) ∈ LieModule.weightSpace L (0 : H → K) := by
  apply (LieModule.mem_weightSpace _ _).mpr
  intro y
  simpa using congrArg Subtype.val (trivial_lie_zero H H y x)

/-- An invariant bilinear form pairs two ordinary weight vectors to zero when
their weights have nonzero sum. -/
theorem invariantForm_orthogonal_weightSpaces {K H V : Type*} [Field K]
    [LieRing H] [LieAlgebra K H] [AddCommGroup V] [Module K V] [LieRingModule H V]
    [LieModule K H V] {α β : H → K} (hne : α + β ≠ 0)
    (B : LinearMap.BilinForm K V) (hB : B.lieInvariant H) {v w : V}
    (hv : v ∈ LieModule.weightSpace V α) (hw : w ∈ LieModule.weightSpace V β) :
    B v w = 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have eq := hB x v w
  rw [(LieModule.mem_weightSpace α v).mp hv, (LieModule.mem_weightSpace β w).mp hw,
    map_smul, LinearMap.smul_apply, map_smul] at eq
  exact (mul_eq_zero.mp (show (α x + β x) * B v w = 0 by
    rw [add_mul]; exact add_eq_zero_iff_eq_neg.mpr eq)).resolve_left hx

/-- An invariant nondegenerate symmetric form restricts to a perfect pairing between
opposite weight spaces in any finite-dimensional module spanned by its weight vectors. -/
theorem perfectPair_opposite_weightSpaces {K H V : Type*} [Field K] [LieRing H] [LieAlgebra K H]
    [AddCommGroup V] [Module K V] [LieRingModule H V] [LieModule K H V] [FiniteDimensional K V]
    (span : (⨆ χ : H → K, LieModule.weightSpace V χ) = ⊤)
    (B : LinearMap.BilinForm K V) (hInv : B.lieInvariant H) (hB : B.Nondegenerate)
    (hSym : B.IsSymm) (α : H → K) :
    (B.compl₁₂ (LieModule.weightSpace V α).toSubmodule.subtype
      (LieModule.weightSpace V (-α)).toSubmodule.subtype).IsPerfPair := by
  have separate (χ : H → K) (v : V) (hv : v ∈ LieModule.weightSpace V χ)
      (h : ∀ w ∈ LieModule.weightSpace V (-χ), B v w = 0) : v = 0 := by
    apply hB.1
    intro w
    apply LieSubmodule.iSup_induction (fun β : H → K ↦ LieModule.weightSpace V β)
      (motive := fun w ↦ B v w = 0) (x := w) (by rw [span]; exact LieSubmodule.mem_top w)
    · intro β y hy
      by_cases he : β = -χ
      · exact h y (he ▸ hy)
      · exact invariantForm_orthogonal_weightSpaces (fun eq ↦ he (eq_neg_of_add_eq_zero_right eq))
          B hInv hv hy
    · exact map_zero _
    · intro u z hu hz
      simp [hu, hz]
  apply LinearMap.IsPerfPair.of_injective <;>
    apply LinearMap.ker_eq_bot.mp <;> apply LinearMap.separatingLeft_iff_ker_eq_bot.mp
  · intro x hx
    exact Subtype.ext (separate α x x.property fun y hy ↦ hx ⟨y, hy⟩)
  · intro y hy
    apply Subtype.ext
    apply separate (-α) y y.property
    intro x hx
    rw [neg_neg] at hx
    exact (hSym.eq _ _).trans (hy ⟨x, hx⟩)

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

/-- The diagonal matrices of trace zero, expressed as the image of the trace-zero
coordinate vectors under the diagonal embedding. -/
def tracelessDiagonal (K n : Type*) [Field K] [Fintype n] [DecidableEq n] :
    Submodule K (Matrix n n K) :=
  let D := Matrix.diagonalLinearMap n K K
  (LinearMap.ker (Matrix.traceLinearMap n K K ∘ₗ D)).map D

/-- Traceless diagonal matrices on a finite nonempty index set have dimension
one less than its cardinality, over any field. -/
theorem finrank_tracelessDiagonal (K n : Type*) [Field K] [Fintype n] [DecidableEq n]
    [Nonempty n] : Module.finrank K (tracelessDiagonal K n) = Fintype.card n - 1 := by
  let D := Matrix.diagonalLinearMap n K K
  let t := Matrix.traceLinearMap n K K ∘ₗ D
  have ht : t ≠ 0 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty n›
    have eq := LinearMap.congr_fun h (Pi.single i (1 : K))
    simp [t, D, Matrix.trace_diagonal] at eq
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ht
  rw [Module.finrank_pi] at dim
  rw [tracelessDiagonal, ← (Submodule.equivMapOfInjective D Matrix.diagonal_injective
    (LinearMap.ker t)).finrank_eq]
  omega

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
