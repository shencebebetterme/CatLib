/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:56:34 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Perron
public import CatLib.CategoryTheory.Dagger.Polar.PositiveSum
public import CatLib.TensorCategory.Condensation.SchurIrreducible

/-! # Normalizing an algebra with simple regular module by a positive convolution idempotent

The positive Perron eigenvector of right convolution by the identity
spans a left ideal for convolution. Its square is therefore a positive
multiple of itself. Rescaling gives an idempotent which is invertible
for ordinary composition.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory Limits
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

namespace Coordinates

variable {I : Type*} {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [CStarCategory C] {A : C} (E : Coordinates I A) {v : I → ℂ}

theorem iso_of_positive (hv : ∀ i, 0 < v i) : IsIso (E.eval v) := by
  have h : v * v⁻¹ = 1 := funext fun i => mul_inv_cancel₀ (hv i).ne'
  exact ⟨E.eval v⁻¹,by rw [← E.mul,mul_comm,h,E.one],by rw [← E.mul,h,E.one]⟩

theorem positive_of_mono (hv : Positive (E.eval v)) [Mono (E.eval v)] (i : I) : 0 < v i := by
  refine lt_of_le_of_ne ((E.positive_iff _).mp hv i) ?_
  intro z
  let p : I → ℂ := Pi.single i (1 : ℂ)
  have u : v * p = 0 := by
    ext1 j
    by_cases h : j = i
    · subst j
      simp [z.symm]
    · simp [p,h]
  have e : E.eval p = 0 := (cancel_mono (E.eval v)).mp (by rw [← E.mul,u,map_zero,zero_comp])
  have k := congrFun (E.eval.injective (e.trans (map_zero E.eval).symm)) i
  simp [p] at k

end Coordinates

variable {C : Type*} [Category* C] [UFC C] {A : C} [MonObj A] [Simple (RightModules.regular A)]

namespace Coordinates
variable {I : Type*} (E : Coordinates I A)

/-- Convolution on the right with the identity morphism in a system of
orthogonal idempotent coordinates. -/
def transfer : (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
  E.eval.symm.toLinearMap.comp (((product A).flip (𝟙 A)).comp E.eval.toLinearMap)

omit [Simple (RightModules.regular A)] in
theorem transfer_eq (x : I → ℂ) :
    E.eval (E.transfer x) = convolution (E.eval x) (𝟙 A) :=
  E.eval.apply_symm_apply _

theorem transfer_positive (j i : I) : 0 < E.transfer (Pi.single j 1) i := by
  let v : I → ℂ := Pi.single j (1 : ℂ)
  have p : Positive (E.eval v) :=
    (E.positive_iff _).mpr (fun k => by simp [v,Pi.single_apply]; split <;> simp)
  have n : E.eval v ≠ 0 := by
    intro h
    have e := congrFun (E.eval.injective (h.trans (map_zero E.eval).symm)) j
    simp [v] at e
  have mon : Mono (E.eval (E.transfer v)) := by
    rw [transfer_eq]
    exact convolution_strict p n
  apply E.positive_of_mono (v := E.transfer v) _ i
  rw [transfer_eq]
  exact positive p ⟨𝟙 A,by simp⟩

end Coordinates

private theorem regular_id_ne_zero : 𝟙 A ≠ 0 := by
  intro e
  apply id_nonzero (RightModules.regular A)
  apply (rightModuleMonad A).forget.map_injective
  exact e

/-- A positive invertible weight defines a right convolution operator
with a unique positive eigenline, independent of the chosen eigenvalue. -/
theorem perron_ray_of_iso {y : A ⟶ A} (hy : Positive y) [IsIso y] :
    ∃ (r : ℝ) (x : A ⟶ A), 0 < r ∧ Positive x ∧ IsIso x ∧
      convolution x y = (r : ℂ) • x ∧
      ∀ z, Positive z → z ≠ 0 → ∀ s : ℝ, convolution z y = (s : ℂ) • z →
        s = r ∧ ∃ c : ℝ, 0 < c ∧ z = (c : ℂ) • x := by
  let : Nontrivial (A ⟶ A) := nontrivial_of_ne _ _ (regular_id_ne_zero (A := A))
  exact CStarCategory.perron ((product A).flip y) (fun _ hx nx =>
    ⟨positive hx hy,convolution_strict_of_iso hx nx hy⟩)

theorem regular_end_ne_zero (x : A ⟶ A) [IsIso x] : x ≠ 0 := by
  intro z
  apply regular_id_ne_zero (A := A)
  simpa only [z,zero_comp] using (IsIso.hom_inv_id x).symm

/-- The positive fixed points for convolution by an invertible positive
idempotent form exactly one ray. -/
theorem fixed_ray {y z : A ⟶ A} (hy : Positive y) [IsIso y] (ey : convolution y y = y)
    (hz : Positive z) (nz : z ≠ 0) (ez : convolution z y = z) :
    ∃ c : ℝ, 0 < c ∧ z = (c : ℂ) • y := by
  obtain ⟨_,_,_,_,_,_,u⟩ := perron_ray_of_iso hy
  obtain ⟨_,a,ha,e⟩ := u y hy (regular_end_ne_zero _) 1 (by simpa using ey)
  obtain ⟨_,b,hb,d⟩ := u z hz nz 1 (by simpa using ez)
  refine ⟨b / a,div_pos hb ha,?_⟩
  rw [d,e,← mul_smul,← Complex.ofReal_mul,div_mul_cancel₀ _ ha.ne']

variable (A) in
/-- An invertible positive convolution idempotent exists without
assuming that the underlying object is multiplicity-free. -/
theorem exists_idempotent :
    ∃ x : A ⟶ A, Positive x ∧ IsIso x ∧ convolution x x = x := by
  obtain ⟨r,x,hr,px,ix,e,u⟩ := perron_ray_of_iso (y := 𝟙 A) ⟨𝟙 A,by simp⟩
  let y := convolution x x
  have py : Positive y := positive px px
  let iy : IsIso y := convolution_iso px px
  have ny : y ≠ 0 := regular_end_ne_zero _
  have ey : convolution y (𝟙 A) = (r : ℂ) • y := by
    rw [show y = convolution x x from rfl,convolution_assoc,e,convolution_smul]
  obtain ⟨_,c,hc,sq⟩ := u y py ny r ey
  change convolution x x = (c : ℂ) • x at sq
  have nc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  refine ⟨(c : ℂ)⁻¹ • x,?_,?_,?_⟩
  · rw [← Complex.ofReal_inv]
    exact px.real_smul (inv_pos.mpr hc).le
  · refine ⟨(c : ℂ) • inv x,?_,?_⟩
    · rw [Linear.smul_comp,Linear.comp_smul,inv_smul_smul₀ nc,IsIso.hom_inv_id]
    · rw [Linear.smul_comp,Linear.comp_smul,smul_inv_smul₀ nc,IsIso.inv_hom_id]
  · rw [smul_convolution,convolution_smul,sq,inv_smul_smul₀ nc]

end CatLib.QuantumSchur
