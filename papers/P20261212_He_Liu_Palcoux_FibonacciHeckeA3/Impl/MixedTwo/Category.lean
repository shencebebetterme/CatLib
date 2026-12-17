/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MixedTwo.Action
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Profiles
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankTwoUniqueness
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Parabolic

/-! # The mixed profile calculation for an exceptional module category

The integer Gram equations follow from normalization of the module
dimension and symmetry of the first generator. The off-diagonal
product coefficients are computed using actual internal Homs.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.MixedTwo
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom Limits Matrix Finset
open scoped goldenRatio MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe v
variable {C : Type*} [Category.{v} C] [FusionCategory ℂ C]

/-- Only three squares from the exceptional fusion table enter
the profile argument. The numbering is that of `candidate.json`. -/
structure Rules (e : Fin 7 ≃ SimpleClass C) : Prop where
  unit : e 0 = fusionUnitClass ℂ
  dim : Row.r2.Realizes e
  square : ∀ s, s = 1 ∨ s = 2 → ∀ j,
    categoryTable ℂ e s s j = (if j = 0 then 1 else 0) +
      (if j = s then 1 else 0) + (if j = 6 then 1 else 0)
  largest : ∀ j, categoryTable ℂ e 6 6 j = ![1,4,4,5,5,9,19] j

namespace Rules
variable {e : Fin 7 ≃ SimpleClass C} (R : Rules e)

def unitIso : (e 0).rep ≅ 𝟙_ C :=
  eqToIso (congrArg SimpleClass.rep R.unit) ≪≫ fusionUnitClassRepIso ℂ

def selfDual (s : Fin 7) (hs : s = 1 ∨ s = 2 ∨ s = 6) : (e s).repᘁ ≅ (e s).rep := by
  let := SimpleClass.fintype ℂ C
  have h := fusionMultiplicity_unit ℂ (e s) (e s)
  rw [← R.unit] at h
  have sq : categoryTable ℂ e s s 0 = 1 := by
    rcases hs with rfl | rfl | rfl
    · exact (R.square 1 (.inl rfl) 0).trans rfl
    · exact (R.square 2 (.inr rfl) 0).trans rfl
    · exact R.largest 0
  have d : e s = fusionDualClass ℂ (e s) := by
    by_contra ne
    rw [ite_eq_right ne] at h
    change (categoryTable ℂ e s s 0 : ℤ) = 0 at h
    rw [sq] at h
    norm_num at h
  let := simple_rightDual ℂ (e s).rep
  exact (SimpleClass.repOfIso ((e s).repᘁ)).symm ≪≫ eqToIso (congrArg SimpleClass.rep d.symm)

include R in
theorem dim_one (s : Fin 7) (hs : s = 1 ∨ s = 2) :
    fusionFPDim ℂ (e s).rep = 1 + 3*φ := by
  erw [R.dim s]
  rcases hs with rfl | rfl <;> change ((1 : ℕ) : ℝ) + (3 : ℕ) * φ = _ <;> norm_num

end Rules

variable {M : Type*} [Category.{v} M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ] [Fintype (SimpleClass M)]

/-- Entries of the action on the seven labeled simples of the acting category. -/
def matrices (e : Fin 7 ≃ SimpleClass C) (s : Fin 7) : Matrix (SimpleClass M) (SimpleClass M) ℤ :=
  moduleActionMatrix ℂ (e s).rep

variable {e : Fin 7 ≃ SimpleClass C} (R : Rules e)

/-- A finite semisimple indecomposable action with seven simples, the
regular trace on `X₆`, and normalized dimensions in `ℕ + ℕ φ`. -/
structure Mixed (e : Fin 7 ≃ SimpleClass C) (M : Type*) [Category.{v} M] [Abelian M]
    [Linear ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)] where
  ss : ∀ i : M, IsFiniteSemisimple i
  irr : IsIndecomposableSemisimpleAction (C := C) (M := M)
  card : Fintype.card (SimpleClass M) = 7
  trace6 : (matrices (M := M) e 6).trace = 27
  d : M → ℝ
  hd : IsModuleFPDimension (C := C) ℂ d
  norm : ∑ i : SimpleClass M, d i.rep ^ 2 = fusionGlobalFPDim (C := C) ℂ
  p : SimpleClass M → Point
  value : ∀ i, d i.rep = (p i).1 + (p i).2 * φ

namespace Mixed
variable (D : Mixed e M)
local notation "N" => matrices (M := M) e

omit [Fintype (SimpleClass M)] in
include R in
theorem unit : N 0 = 1 := by
  rw [← moduleActionMatrix_unit (C := C) (M := M) ℂ]
  ext i j
  exact congrArg Nat.cast (Linear.homCongr ℂ (Iso.refl i.rep)
    ((actionRight C j.rep).mapIso R.unitIso)).finrank_eq

include R D in
theorem symmetric (s : Fin 7) (hs : s = 1 ∨ s = 2 ∨ s = 6) : (N s)ᵀ = N s := by
  unfold matrices
  rw [← moduleActionMatrix_rightDual ℂ D.ss]
  ext i j
  exact congrArg Nat.cast (Linear.homCongr ℂ (Iso.refl i.rep)
    ((actionRight C j.rep).mapIso (R.selfDual s hs))).finrank_eq

include R D in
theorem square (s : Fin 7) (hs : s = 1 ∨ s = 2) :
    N s * N s = 1 + N s + N 6 := by
  let := SimpleClass.fintype ℂ C
  rw [← unit (M := M) R]
  unfold matrices
  rw [← moduleActionMatrix_tensor ℂ D.ss, moduleActionMatrix_expand ℂ, ← e.sum_comp]
  have sq : ∀ j, Module.finrank ℂ ((e j).rep ⟶ (e s).rep ⊗ (e s).rep) =
      (if j = 0 then 1 else 0) + (if j = s then 1 else 0) + (if j = 6 then 1 else 0) :=
    R.square s hs
  simp [sq, add_smul, sum_add_distrib, ite_smul]

include R D in
theorem square6 (i : SimpleClass M) :
    (N 6 * N 6) i i = N 0 i i + 4*N 1 i i + 4*N 2 i i + 5*N 3 i i + 5*N 4 i i +
      9*N 5 i i + 19*N 6 i i := by
  let := SimpleClass.fintype ℂ C
  unfold matrices
  rw [← moduleActionMatrix_tensor ℂ D.ss, moduleActionMatrix_expand ℂ, ← e.sum_comp]
  have sq : ∀ j, Module.finrank ℂ ((e j).rep ⟶ (e 6).rep ⊗ (e 6).rep) =
      ![1,4,4,5,5,9,19] j := R.largest
  simp only [sq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num [Fin.sum_univ_succ, add_assoc]

end Mixed

/-- The same coefficient calculation works for the off-diagonal block
from a two-simple module to a module of rank `2t`. -/
structure Scaled (e : Fin 7 ≃ SimpleClass C) (M : Type*) [Category.{v} M] [Abelian M]
    [Linear ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)] (t : ℕ) where
  pos : 0 < t
  ss : ∀ i : M, IsFiniteSemisimple i
  irr : IsIndecomposableSemisimpleAction (C := C) (M := M)
  d : M → ℝ
  hd : IsModuleFPDimension (C := C) ℂ d
  norm : ∑ i : SimpleClass M, d i.rep ^ 2 = fusionGlobalFPDim (C := C) ℂ
  p : SimpleClass M → Point
  value : ∀ i, d i.rep = Real.sqrt (t : ℝ) * ((p i).1 + (p i).2 * φ)

namespace Scaled
variable {t : ℕ} (D : Scaled e M t)
local notation "N" => matrices (M := M) e

include R D in
theorem symmetric (s : Fin 7) (hs : s = 1 ∨ s = 2 ∨ s = 6) : (N s)ᵀ = N s := by
  unfold matrices
  rw [← moduleActionMatrix_rightDual ℂ D.ss]
  ext i j
  exact congrArg Nat.cast (Linear.homCongr ℂ (Iso.refl i.rep)
    ((actionRight C j.rep).mapIso (R.selfDual s hs))).finrank_eq

include R in
theorem pair (i j : SimpleClass M) :
    t * (a D.p i * a D.p j + b D.p i * b D.p j) = N 0 i j + N 1 i j + N 2 i j +
      2*N 3 i j + 2*N 4 i j + 3*N 5 i j + 8*N 6 i j ∧
    t * (a D.p i * b D.p j + b D.p i * a D.p j + b D.p i * b D.p j) =
      3*N 1 i j + 3*N 2 i j + 3*N 3 i j + 3*N 4 i j + 6*N 5 i j + 12*N 6 i j := by
  let := SimpleClass.fintype ℂ C
  let : Nonempty (SimpleClass M) := ⟨i⟩
  let rep (Y : M) := fusionWitness (C := C) ℂ j.rep Y
  let : (actionRight C j.rep).Additive := Functor.additive_of_preserves_binary_products _
  let r (s : Fin 7) := Module.finrank ℂ (i.rep ⟶ (e s).rep ⊙ₗ j.rep)
  have z : D.d i.rep * D.d j.rep = (∑ s : Fin 7, (r s : ℝ) * Row.r2.dim s) := by
    rw [mul_comm, ← Frobenius.Local.internalHom_fpDim D.hd D.irr D.ss D.norm rep i.rep,
      fusionFPDim_sum_simples, ← e.sum_comp]
    apply sum_congr rfl
    intro s _
    erw [R.dim s, (actingHomLinearEquiv ℂ (rep i.rep) _).finrank_eq,
      ← (D.ss _).finrank_simple_swap ℂ i]
  let x := D.p i
  let y := D.p j
  have nat : (((t*(x.1*y.1+x.2*y.2) : ℕ) : ℝ) +
      ((t*(x.1*y.2+x.2*y.1+x.2*y.2) : ℕ) : ℝ)*φ) =
      ((r 0+r 1+r 2+2*r 3+2*r 4+3*r 5+8*r 6 : ℕ) : ℝ) +
      ((3*r 1+3*r 2+3*r 3+3*r 4+6*r 5+12*r 6 : ℕ) : ℝ)*φ := by
    rw [D.value, D.value] at z
    norm_num [Fin.sum_univ_succ, Row.dim, Row.a, Row.b] at z
    dsimp only [x, y]
    push_cast
    rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)] at z
    linear_combination z - (t : ℝ) * ((D.p i).2 : ℝ) * ((D.p j).2 : ℝ) * Real.goldenRatio_sq
  have nat' := GoldenRatio.coeff_nat nat
  change (((t : ℤ) * ((x.1 : ℤ)*y.1 + (x.2 : ℤ)*y.2) = (r 0 : ℤ)+r 1+r 2+2*r 3+2*r 4+3*r 5+8*r 6) ∧
    (t : ℤ) * ((x.1 : ℤ)*y.2 + (x.2 : ℤ)*y.1 + (x.2 : ℤ)*y.2) = 3*(r 1 : ℤ)+3*r 2+3*r 3+3*r 4+6*r 5+12*r 6)
  exact_mod_cast nat'

include R in
theorem eigen (s : Fin 7) (hs : s = 1 ∨ s = 2) :
    N s *ᵥ a D.p = a D.p + (3 : ℤ) • b D.p ∧
    N s *ᵥ b D.p = (3 : ℤ) • a D.p + (4 : ℤ) • b D.p := by
  let X := (e s).rep
  have step (i : SimpleClass M) :
      (N s *ᵥ a D.p) i = a D.p i + 3*b D.p i ∧
      (N s *ᵥ b D.p) i = 3*a D.p i + 4*b D.p i := by
    let v (j : SimpleClass M) := Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep)
    have z : (∑ j, (v j : ℝ) * D.d j.rep) = (1+3*φ) * D.d i.rep := by
      dsimp only [v]
      simp_rw [(D.ss _).finrank_simple_swap ℂ]
      rw [Frobenius.Local.dim_sum D.hd D.ss, D.hd.action, R.dim_one s hs]
    have val : ((∑ j, v j * (D.p j).1 : ℕ) : ℝ) +
        ((∑ j, v j * (D.p j).2 : ℕ) : ℝ) * φ =
        (((D.p i).1 + 3*(D.p i).2 : ℕ) : ℝ) + ((3*(D.p i).1 + 4*(D.p i).2 : ℕ) : ℝ) * φ := by
      simp_rw [D.value, mul_left_comm _ (Real.sqrt (t : ℝ)), ← mul_sum] at z
      have ht : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast D.pos)).ne'
      replace z := mul_left_cancel₀ ht z
      simp_rw [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul] at z
      push_cast
      linear_combination z + 3*((D.p i).2 : ℝ) * Real.goldenRatio_sq
    have h := GoldenRatio.coeff_nat val
    have swap (j) : N s i j = (v j : ℤ) :=
      (congrFun (congrFun (symmetric R D s (by tauto)) i) j).symm
    simp only [mulVec, dotProduct, swap, a, b]
    exact_mod_cast h
  exact ⟨funext fun i => (step i).1, funext fun i => (step i).2⟩

include R in
/-- The mixed Gram matrix is forced by the specified normalization and
the symmetry of the first generator. -/
theorem gram :
    t * ∑ i, (D.p i).1^2 = 84 ∧ t * ∑ i, (D.p i).1*(D.p i).2 = 132 ∧ t * ∑ i, (D.p i).2^2 = 216 := by
  let x := ∑ i, (D.p i).1^2
  let y := ∑ i, (D.p i).1*(D.p i).2
  let z := ∑ i, (D.p i).2^2
  have global : ((t*x + t*z : ℕ) : ℝ) + ((2*(t*y) + t*z : ℕ) : ℝ) * φ = (300 : ℕ) + (480 : ℕ)*φ := by
    have step (i) : D.d i.rep ^ 2 = (t : ℝ) * ((((D.p i).1 : ℝ)^2 + (D.p i).2^2) +
        (2 * (D.p i).1 * (D.p i).2 + (D.p i).2^2)*φ) := by
      rw [D.value, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      congr 1
      linear_combination ((D.p i).2 : ℝ)^2 * Real.goldenRatio_sq
    have z1 := D.norm
    let := SimpleClass.fintype ℂ C
    rw [fusionGlobalFPDim_numbering ℂ e] at z1
    simp_rw [show ∀ s : Fin 7, fusionFPDim ℂ (e s).rep = Row.r2.dim s from R.dim] at z1
    erw [Row.r2.sum_squares] at z1
    simp_rw [step, ← mul_sum] at z1
    simp only [sum_add_distrib, ← sum_mul, mul_assoc, ← mul_sum] at z1
    dsimp only [x, y, z]
    push_cast
    linear_combination z1 + (216 + 132*φ)*Real.goldenRatio_sq
  obtain ⟨u,w⟩ := GoldenRatio.coeff_nat global
  have ab : (a D.p) ⬝ᵥ (N 1 *ᵥ b D.p) = (N 1 *ᵥ a D.p) ⬝ᵥ b D.p := by
    rw [dotProduct_mulVec, ← mulVec_transpose, symmetric R D 1 (.inl rfl)]
  obtain ⟨ea, eb⟩ := eigen R D 1 (.inl rfl)
  rw [ea, eb] at ab
  have xx : a D.p ⬝ᵥ a D.p = x := by
    simp [dotProduct, a, x, pow_two]
  have xy : a D.p ⬝ᵥ b D.p = y := by simp [dotProduct, a, b, y]
  have yy : b D.p ⬝ᵥ b D.p = z := by simp [dotProduct, b, z, pow_two]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, xx, xy, yy] at ab
  change t*x = 84 ∧ t*y = 132 ∧ t*z = 216
  have eq : x + y = z := by omega
  have txy : t*x + t*y = t*z := by rw [← mul_add, eq]
  omega

end Scaled

namespace Mixed
variable (D : Mixed e M)
local notation "N" => matrices (M := M) e

def scaled : Scaled e M 1 :=
  ⟨by decide, D.ss, D.irr, D.d, D.hd, D.norm, D.p, fun i => by simpa using D.value i⟩

include R in
theorem pair (i j : SimpleClass M) :
    a D.p i * a D.p j + b D.p i * b D.p j = N 0 i j + N 1 i j + N 2 i j +
      2*N 3 i j + 2*N 4 i j + 3*N 5 i j + 8*N 6 i j ∧
    a D.p i * b D.p j + b D.p i * a D.p j + b D.p i * b D.p j =
      3*N 1 i j + 3*N 2 i j + 3*N 3 i j + 3*N 4 i j + 6*N 5 i j + 12*N 6 i j := by
  simpa only [scaled, Nat.cast_one, one_mul] using Scaled.pair R D.scaled i j

include R in
theorem eigen (s : Fin 7) (hs : s = 1 ∨ s = 2) :
    N s *ᵥ a D.p = a D.p + (3 : ℤ) • b D.p ∧
    N s *ᵥ b D.p = (3 : ℤ) • a D.p + (4 : ℤ) • b D.p := by
  simpa only [scaled, Nat.cast_one, one_mul] using Scaled.eigen R D.scaled s hs

include R in
theorem gram :
    ∑ i, (D.p i).1^2 = 84 ∧ ∑ i, (D.p i).1*(D.p i).2 = 132 ∧ ∑ i, (D.p i).2^2 = 216 := by
  simpa only [scaled, Nat.cast_one, one_mul] using Scaled.gram R D.scaled

include R in
theorem numerical : Action D.p N where
  card := D.card
  pos i := by
    have h := D.hd.simple_pos i
    rw [D.value] at h
    by_contra bad
    have z : (D.p i).1 = 0 := by omega
    have z' : (D.p i).2 = 0 := by omega
    simp [z, z'] at h
  xx := (gram R D).1
  xy := (gram R D).2.1
  yy := (gram R D).2.2
  unit := unit R
  nonneg _ _ _ := Int.natCast_nonneg _
  constant i j := (pair R D i j).1
  linear i j := (pair R D i j).2
  symmetric := symmetric R D
  square := square R D
  eigenA i hi := (eigen R D i hi).1
  eigenB i hi := (eigen R D i hi).2
  square6 := square6 R D
  trace6 := D.trace6

end Mixed
end CatLib.MoritaClassification.MixedTwo
