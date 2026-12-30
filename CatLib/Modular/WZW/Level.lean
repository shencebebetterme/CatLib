/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:31:18 +08:00
-/
module

public import CatLib.LieTheory.RootSystem.AffineOrbits
public import CatLib.Modular.LevelFourier
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-! # The finite Fourier transform of a based root system

The integral form on the coroot lattice identifies its dual with the
weight lattice. Index the Weyl transform by interior weights at shifted
level `κ`. The orbit partition and cancellation at walls are theorems.
See Bakalov–Kirillov §3.3 and Kac, *Infinite-dimensional Lie algebras*, §13.
-/

@[expose] public section
noncomputable section
namespace CatLib

open Module
open scoped Classical

/-- If the scaled lattice lies in its dual, the quotient of the dual by
the scaled lattice is finite. -/
theorem finite_levelQuotient {V I : Type*} [AddCommGroup V] [Module ℝ V] [Finite I]
    (b : Basis I ℝ V) (B : LinearMap.BilinForm ℝ V) (hn : B.Nondegenerate)
    (hs : B.IsSymm) (L : Submodule ℤ V) (hL : L = B.dualSubmodule (Submodule.span ℤ (Set.range b)))
    (κ : ℝ) (hκ : κ ≠ 0) (ht : ∀ v ∈ Submodule.span ℤ (Set.range b), κ • v ∈ L) :
    Finite (L ⧸ levelPeriods B L κ) := by
  let _ := Fintype.ofFinite I
  let Q := Submodule.span ℤ (Set.range b)
  let c : Basis I ℤ L := by
    rw [hL, B.dualSubmodule_span_of_basis hn b]
    exact (B.dualBasis hn b).restrictScalars ℤ
  let _ := Module.Free.of_basis c
  let _ := Module.Finite.of_basis c
  have hd : B.dualSubmodule L = Q := by
    rw [hL, B.dualSubmodule_dualSubmodule_of_basis hn hs b]
  let f : Q →ₗ[ℤ] L :=
    { toFun := fun v => ⟨κ • (v : V), ht _ v.property⟩
      map_add' := fun x y => Subtype.ext (smul_add κ (x : V) (y : V))
      map_smul' := fun k x => Subtype.ext (smul_comm κ k (x : V)) }
  have hf (v : Q) : f v ∈ levelPeriods B L κ := by
    change κ⁻¹ • (κ • (v : V)) ∈ B.dualSubmodule L
    rw [inv_smul_smul₀ hκ, hd]
    exact v.property
  have hi : Function.Injective (f.codRestrict _ hf) := by
    intro x y h
    exact Subtype.ext (smul_right_injective V hκ (congrArg (fun z => (z.val.val : V)) h))
  refine Submodule.finiteQuotientOfFreeOfRankEq _ (le_antisymm (Submodule.finrank_le _) ?_)
  have le := LinearMap.finrank_le_finrank_of_injective hi
  rwa [finrank_eq_card_basis c, ← finrank_eq_card_basis (b.restrictScalars ℤ)]

namespace WZW
open LieTheory.Affine AlternatingFourier

variable {ι M V : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup V] [Module ℝ V]
  (P : RootPairing ι ℝ M V)

/-- Inverting the linear part leaves the sign in a Weyl sum unchanged. -/
theorem weylSign_inv [FiniteDimensional ℝ V] (w : Weyl P) : sign P w⁻¹ = sign P w := by
  apply mul_right_cancel₀ ((Group.isUnit w).map (sign P)).ne_zero
  rw [← map_mul, inv_mul_cancel, map_one, sign_sq]

/-- A symmetric nondegenerate Weyl-invariant form integral on coroots.
For the basic form the short coroots have squared length two. -/
structure LevelForm extends P.flip.InvariantForm where
  nondegenerate : form.Nondegenerate
  integral : P.corootSpan ℤ ≤ form.dualSubmodule (P.corootSpan ℤ)

namespace LevelForm
variable {P} (F : LevelForm P)

/-- The integral dual of the coroot lattice. -/
abbrev lattice : Submodule ℤ V := F.form.dualSubmodule (P.corootSpan ℤ)

theorem invariant (w : Weyl P) (x y : V) :
    F.form (w.val x) (w.val y) = F.form x y := by
  obtain ⟨w,hw⟩ := w
  change F.form (w x) (w y) = _
  induction hw using Subgroup.closure_induction'' generalizing x y with
  | mem w hw | inv_mem w hw =>
    obtain ⟨i,rfl⟩ := hw
    exact F.isOrthogonal_reflection i x y
  | one => rfl
  | mul g h _ _ ih jh => exact (ih (h x) (h y)).trans (jh x y)

theorem stable (w : Weyl P) (x : F.lattice) : w.val x ∈ F.lattice := by
  intro y hy
  have h := P.mem_corootSpan_of_mem_closure_range_coreflection (w⁻¹).property hy
  have e := F.invariant w x ((w⁻¹).val y)
  rw [show w.val ((w⁻¹).val y) = y from w.val.apply_symm_apply _] at e
  change F.form (w.val x) y ∈ (1 : Submodule ℤ ℝ)
  rw [e]
  exact x.property _ h

/-- Weyl action on the weight lattice, prior to reduction by the period lattice. -/
@[instance_reducible] def action : MulAction (Weyl P) F.lattice where
  smul w x := ⟨_,F.stable w x⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem translations (κ : ℕ) (v : V) (hv : v ∈ P.corootSpan ℤ) :
    (κ : ℝ) • v ∈ F.lattice := by
  rw [Nat.cast_smul_eq_nsmul]
  exact F.lattice.toAddSubgroup.nsmul_mem (F.integral hv) κ

/-- The group `P / κ Q∨`. -/
abbrev GroupAt (κ : ℕ) := F.lattice ⧸ levelPeriods F.form F.lattice κ

theorem symmetric : F.form.IsSymm := LinearMap.BilinForm.isSymm_iff.mpr F.symm

variable [P.IsRootSystem] (b : P.Base)

theorem corootSpan_eq :
    P.corootSpan ℤ = Submodule.span ℤ (Set.range b.toCoweightBasis) := by
  have e : Set.range b.toCoweightBasis = P.coroot '' (b.support : Set ι) := by
    ext x
    simp [Set.mem_image, Set.mem_range]
  rw [e, b.span_int_coroot_support]

variable [Finite ι]

include b in
theorem period (κ : ℕ) (x y : F.lattice) :
    (Submodule.Quotient.mk x : F.GroupAt κ) = Submodule.Quotient.mk y ↔
      (κ : ℝ)⁻¹ • ((x : V) - y) ∈ P.corootSpan ℤ := by
  rw [Submodule.Quotient.eq]
  change _ ∈ F.form.dualSubmodule F.lattice ↔ _
  have hd : F.form.dualSubmodule F.lattice = P.corootSpan ℤ := by
    unfold lattice
    rw [corootSpan_eq b, F.form.dualSubmodule_dualSubmodule_of_basis F.nondegenerate F.symmetric]
  rw [hd]
  rfl

include b in
theorem finite_groupAt (κ : ℕ) (hκ : 0 < κ) : Finite (F.GroupAt κ) := by
  refine finite_levelQuotient b.toCoweightBasis F.form F.nondegenerate F.symmetric F.lattice
    ?_ κ (by exact_mod_cast hκ.ne') ?_
  · rw [← corootSpan_eq b]
  · rw [← corootSpan_eq b]; exact F.translations κ

/-- The Weyl action on `P / κ Q∨` preserves the exponential pairing. -/
@[instance_reducible] def quotientAction (κ : ℕ) : MulAction (Weyl P) (F.GroupAt κ) :=
  letI := F.action
  levelAction F.form F.lattice κ
    (fun (w : Weyl P) x y => F.invariant w x y)

variable [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  (κ : ℕ) (hκ : 0 < κ)

include hκ in
theorem finite_interior : Finite (Interior P b F.lattice κ) := by
  let := F.quotientAction κ
  let := F.finite_groupAt b κ hκ
  have inj := orbit_injective P b F.lattice κ Submodule.Quotient.mk (F.period b κ)
    F.stable (fun _ _ => rfl) (by exact_mod_cast hκ.ne')
  exact Finite.of_injective (fun x => orbit P b F.lattice κ
    (Submodule.Quotient.mk (p := levelPeriods F.form F.lattice κ)) (x, 1))
      (fun _ _ h => (Prod.mk.inj (inj h)).1)

/-- Normalized alternating sum with a positive exponential. For the
Kac–Peterson normalization `m` is the number of positive roots. -/
def matrix [Fintype (Weyl P)] [Fintype (F.GroupAt κ)] (m : ℕ) :
    Matrix (Interior P b F.lattice κ) (Interior P b F.lattice κ) ℂ :=
  letI := F.quotientAction κ
  normalizedMatrix (levelBicharacter F.form F.symmetric F.lattice κ)
    (sign P) (fun x : Interior P b F.lattice κ => Submodule.Quotient.mk x.val)
    (weylScale (F.GroupAt κ) m)

include hκ in
/-- Orthogonality on the actual open alcove. No orbit chart or choice
of a longest element is required as input. -/
theorem matrix_unitary [Fintype (Weyl P)] [Fintype (F.GroupAt κ)]
    [Fintype (Interior P b F.lattice κ)] [DecidableEq (Interior P b F.lattice κ)] (m : ℕ) :
    F.matrix b κ m ∈ Matrix.unitaryGroup _ ℂ := by
  let := F.action
  let := F.quotientAction κ
  let := b.toCoweightBasis.finiteDimensional_of_finite
  let q : F.lattice → F.GroupAt κ := Submodule.Quotient.mk
  let : Fintype (Singular P b F.lattice κ q) := Fintype.ofFinite _
  have nz : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ.ne'
  let e := chart P b F.lattice κ q (F.period b κ) F.stable (fun _ _ => rfl) nz
  have hs := stabilizer P b F.lattice κ q (F.period b κ) F.stable (fun _ _ => rfl)
    (F.translations κ) (Submodule.Quotient.mk_surjective _) nz
  refine normalizedMatrix_unitary (levelBicharacter F.form F.symmetric F.lattice κ)
    (sign P) (fun x : Interior P b F.lattice κ => q x.val) e (fun _ _ => rfl) hs
    (levelBicharacter_invariant F.form F.symmetric F.lattice κ (fun _ _ => rfl)
      (fun w x y => F.invariant w x y)) ?_
    (levelBicharacter_symmetric F.form F.symmetric F.lattice κ) _ (weylSign_inv P) ?_ (weylScale_norm _ m)
  · refine levelBicharacter_injective _ _ _ _ b.toCoweightBasis F.nondegenerate ?_
    rw [← corootSpan_eq b]
  · intro w
    change star ((↑(LinearEquiv.det w.val) : ℝ) : ℂ) = _
    rw [Complex.star_def, Complex.conj_ofReal]
    rfl

include hκ in
/-- Invertibility holds without postulating a modular category. -/
theorem matrix_isUnit [Fintype (Weyl P)] [Fintype (F.GroupAt κ)]
    [Fintype (Interior P b F.lattice κ)] [DecidableEq (Interior P b F.lattice κ)] (m : ℕ) :
    IsUnit (F.matrix b κ m) := by
  have h := F.matrix_unitary b κ hκ m
  exact ⟨⟨_, _, h.2, h.1⟩, rfl⟩

omit [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
/-- The entry is a Weyl alternant evaluated on lattice lifts, with
no choice of a representative for any quotient class. -/
theorem matrix_apply [Fintype (Weyl P)] [Fintype (F.GroupAt κ)] (m : ℕ)
    (x y : Interior P b F.lattice κ) :
    F.matrix b κ m x y = weylScale (F.GroupAt κ) m *
      ∑ w : Weyl P, sign P w * Complex.exp
        ((F.form (w.val x.val) y.val / κ : ℝ) * (2 * (Real.pi : ℂ) * Complex.I)) := rfl

end LevelForm
end WZW
end CatLib
