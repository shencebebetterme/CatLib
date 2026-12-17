/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:35:29 +08:00
-/
module

public import CatLib.Modular.WZW.Level
import CatLib.LieTheory.RootSystem.Weights

/-! # An integral invariant form from simple coroot lengths

For a simple coroot `αᵢ∨` of squared length `2 mᵢ`, prescribe
`B(αᵢ∨, y) = mᵢ αᵢ(y)`. Symmetry of the resulting Gram matrix suffices
to prove Weyl invariance, nondegeneracy and integrality on the coroot lattice.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.LevelForm
open Module RootPairing
open scoped Classical

variable {ι M V : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup V] [Module ℝ V]
  {P : RootPairing ι ℝ M V} [P.IsRootSystem] (b : P.Base) (m : b.support → ℕ)

/-- The form with prescribed simple-coroot rows. -/
def fromRows : LinearMap.BilinForm ℝ V :=
  b.toCoweightBasis.constr ℝ fun i => (m i : ℝ) • P.root' i

theorem fromRows_apply (i : b.support) (x : V) :
    fromRows b m (P.coroot i) x = m i * P.root' i x := by
  unfold fromRows
  rw [← b.toCoweightBasis_apply i, Basis.constr_basis]
  rfl

variable (positive : ∀ i, 0 < m i)
  (sym : ∀ i j : b.support, (m i : ℝ) * P.pairing i j = (m j : ℝ) * P.pairing j i)

include sym in
theorem fromRows_symm : (fromRows b m).IsSymm := by
  apply (LinearMap.BilinForm.isSymm_iff_basis b.toCoweightBasis).mpr
  intro i j
  simp only [b.toCoweightBasis_apply, fromRows_apply, root'_coroot_eq_pairing]
  exact sym i j

include positive sym in
theorem fromRows_nondegenerate : (fromRows b m).Nondegenerate := by
  apply (LinearMap.BilinForm.isSymm_iff.mp (fromRows_symm b m sym)).isRefl.nondegenerate_iff_separatingRight.mpr
  intro y hy
  apply P.toLinearMap.flip.toPerfPair.injective
  rw [map_zero]
  apply b.toWeightBasis.ext
  intro i
  have h := hy (P.coroot i)
  rw [fromRows_apply] at h
  rw [b.toWeightBasis_apply]
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (positive i).ne')

include sym in
theorem simple_invariant (i : b.support) (x y : V) :
    fromRows b m (P.coreflection i x) (P.coreflection i y) = fromRows b m x y := by
  rw [P.coreflection_apply, P.coreflection_apply, LinearMap.map_sub₂, LinearMap.map_smul₂,
    map_sub, map_smul, smul_eq_mul, smul_eq_mul,
    (fromRows_symm b m sym).eq x (P.coroot i), fromRows_apply, fromRows_apply, map_sub,
    map_smul, smul_eq_mul, P.root'_coroot_eq_pairing, pairing_same]
  ring

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced]

include sym in
theorem fromRows_invariant (w : P.flip.Aut) (hw : w ∈ P.flip.weylGroup) (x y : V) :
    fromRows b m (w • x) (w • y) = fromRows b m x y := by
  rw [← LieTheory.closure_simpleReflections_eq_weylGroup P.flip b.flip] at hw
  induction hw using Subgroup.closure_induction'' generalizing x y with
  | mem w hw | inv_mem w hw =>
    obtain ⟨i,hi,rfl⟩ := hw
    simpa only [Equiv.reflection_inv, Equiv.reflection_smul, ← coreflection_eq_flip_reflection] using
      simple_invariant b m sym ⟨i,hi⟩ x y
  | one => simp
  | mul g h _ _ ih jh => rw [mul_smul, mul_smul, ih, jh]

include positive sym in
theorem fromRows_ne_zero (i : ι) : fromRows b m (P.coroot i) (P.coroot i) ≠ 0 := by
  obtain ⟨j,hj,w,hw,e⟩ := LieTheory.exists_simpleReflection_word P.flip b.flip i
  rw [LieTheory.closure_simpleReflections_eq_weylGroup P.flip b.flip] at hw
  change w • P.coroot j = P.coroot i at e
  rw [← e, fromRows_invariant b m sym w hw]
  let a : b.support := ⟨j,hj⟩
  change fromRows b m (P.coroot a) (P.coroot a) ≠ 0
  rw [fromRows_apply, root'_coroot_eq_pairing, pairing_same]
  exact mul_ne_zero (by exact_mod_cast (positive a).ne') two_ne_zero

omit [Finite ι] [P.IsReduced] in
theorem fromRows_integral :
    P.corootSpan ℤ ≤ (fromRows b m).dualSubmodule (P.corootSpan ℤ) := by
  rw [corootSpan_eq b, Submodule.span_le]
  rintro _ ⟨i,rfl⟩ y hy
  rw [← corootSpan_eq b] at hy
  obtain ⟨n,hn⟩ := P.mem_coweightLattice.mp (P.corootSpan_le_coweightLattice hy) i
  change fromRows b m (b.toCoweightBasis i) y ∈ (1 : Submodule ℤ ℝ)
  rw [b.toCoweightBasis_apply, fromRows_apply, hn]
  exact Submodule.mem_one.mpr ⟨(m i : ℤ) * n, by simp⟩

/-- Construct the form on the whole root system from simple-coroot lengths. -/
def ofLengths (positive : ∀ i, 0 < m i)
    (sym : ∀ i j : b.support, (m i : ℝ) * P.pairing i j = (m j : ℝ) * P.pairing j i) :
    LevelForm P where
  form := fromRows b m
  symm := LinearMap.BilinForm.isSymm_iff.mp (fromRows_symm b m sym)
  nondegenerate := fromRows_nondegenerate b m positive sym
  integral := fromRows_integral b m
  ne_zero := fromRows_ne_zero b m positive sym
  isOrthogonal_reflection i := by
    intro x y
    simpa only [Equiv.reflection_smul] using
      fromRows_invariant b m sym _ (P.flip.reflection_mem_weylGroup i) x y

section Coordinates
variable (F : LevelForm P)

omit [P.IsCrystallographic] [P.IsReduced] in
theorem lattice_eq_span :
    F.lattice = Submodule.span ℤ (Set.range (F.form.dualBasis F.nondegenerate b.toCoweightBasis)) := by
  unfold lattice
  rw [corootSpan_eq b, F.form.dualSubmodule_span_of_basis F.nondegenerate]

/-- Integral Dynkin coordinates in the basis dual to the simple coroots. -/
def coordinates : F.lattice ≃ (b.support → ℤ) :=
  let d := F.form.dualBasis F.nondegenerate b.toCoweightBasis
  (LinearEquiv.ofEq _ _ (lattice_eq_span b F)).toEquiv.trans
    (d.restrictScalars ℤ).equivFun.toEquiv

omit [P.IsCrystallographic] [P.IsReduced] in
theorem coordinates_apply (x : F.lattice) (i : b.support) :
    (coordinates b F x i : ℝ) = F.form x (P.coroot i) := by
  let y := LinearEquiv.ofEq _ _ (lattice_eq_span b F) x
  have h := (F.form.dualBasis F.nondegenerate b.toCoweightBasis).restrictScalars_repr_apply ℤ y i
  rw [F.form.dualBasis_repr_apply F.nondegenerate, b.toCoweightBasis_apply] at h
  exact h

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] in
/-- Evaluation on a long root agrees with pairing against its coroot in
the normalization where that coroot has squared length two. -/
theorem root_apply_of_length_two {i : ι} (hi : F.form (P.coroot i) (P.coroot i) = 2) (x : V) :
    P.root' i x = F.form x (P.coroot i) := by
  have h := F.invariant ⟨P.coreflection i, Subgroup.subset_closure (Set.mem_range_self i)⟩ x (P.coroot i)
  change F.form (P.coreflection i x) (P.coreflection i (P.coroot i)) = _ at h
  rw [P.coreflection_apply_self, P.coreflection_apply, map_neg, LinearMap.map_sub₂,
    LinearMap.map_smul₂, smul_eq_mul, hi] at h
  linarith

end Coordinates
end CatLib.WZW.LevelForm
