/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:59:03 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Signs
public import CatLib.Modular.SelfCrossing
public import CatLib.NumberTheory.GaussianTorsion
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion

/-! # The twist bound for the non-Tannakian complement

When the exceptional multiplicity is zero, the self-crossing has normalized
eigenvalues among the fourth roots of unity. Consequently the fourth power
of the exceptional twist belongs to the Gaussian field.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "L" => SimpleClass C
local notation "Z" => centralizerClasses ℂ (⊤ : ObjectProperty C)
local notation "d" => (fun i : L => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : L => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (r : RibbonStructure C)
local notation "t" => twistScalar ℂ r
local notation "x" => ribbonSimpleDimensionOver ℂ r ρ
include h


open IntermediateField
open scoped IntermediateField

theorem square_sum (f : L → ℂ) (hf : ∀ i, i ≠ ρ → f i = d i) :
    ∑ i : L, (fusionMultiplicity ℂ ρ.rep ρ.rep i.rep : ℂ) * f i =
      N + (κ : ℂ) * f ρ := by
  rw [← sum_erase_add _ _ (mem_univ ρ), Int.cast_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have ne := (mem_erase.mp hi).1
  have e := (h.square_multiplicity ne).trans (h.fusion_natural ne)
  have eq : fusionMultiplicity ℂ ρ.rep ρ.rep i.rep =
      fusionMultiplicity ℂ i.rep ρ.rep ρ.rep := by exact_mod_cast e
  simp [eq, hf i ne, h.fusion_natural ne, sq]

theorem ribbon_quadratic : x ^ 2 = N + (κ : ℂ) * x := by
  unfold ribbonSimpleDimensionOver
  rw [sq, ← pivotalDimension_tensor, pivotalDimension_sum_simples]
  exact h.square_sum _ (fun _ hi => h.pivotal_dimension _ hi)

theorem twist_sq_dimension_mem (zero : κ = 0) (R : Subring ℂ)
    (roots : ∀ j, j ≠ ρ → ∃ u : ℂ, u ∈ R ∧ u ^ 2 = t j) :
    t ρ ^ 2 * x ∈ R := by
  rw [twist_sq_dimension]
  apply R.sum_mem
  intro j _
  by_cases hj : j = ρ
  · subst j
    let : Subsingleton (ρ.rep ⟶ ρ.rep ⊗ ρ.rep) := Module.finrank_zero_iff.mp zero
    have e : channelCrossing ℂ r ρ ρ = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
    simp [e]
  obtain ⟨u,hu,sq⟩ := roots j hj
  have nz : u ≠ 0 := fun e => (Vafa.twistUnit ℂ r j).ne_zero (by
    change t j = 0
    rw [← sq, e, zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨m,eq⟩ := channelCrossing_trace ℂ r ρ j sq nz
  rw [← eq, ribbonSimpleDimensionOver, h.pivotal_dimension _ hj]
  dsimp only
  rw [h.fusion_natural hj,
    Complex.ofReal_natCast]
  exact R.mul_mem (natCast_mem R _) (R.mul_mem (intCast_mem R _) hu)

/-- A sixteenth-root bound valid for every ribbon structure. -/
theorem twist_pow_sixteen (zero : κ = 0) : t ρ ^ 16 = 1 := by
  let K := ℚ⟮Complex.I⟯
  have m : t ρ ^ 2 * x ∈ K := by
    apply h.twist_sq_dimension_mem r zero K.toSubring
    intro j hj
    rcases sq_eq_one_iff.mp (h.twist_sq r hj) with e | e
    · exact ⟨1, K.one_mem, by rw [e, one_pow]⟩
    exact ⟨Complex.I,mem_adjoin_simple_self ℚ _,Complex.I_sq.trans e.symm⟩
  have eq : x ^ 2 = (N : ℂ) := by rw [h.ribbon_quadratic r, zero]; simp
  have nz : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h.mass_positive.ne'
  have mem : t ρ ^ 4 ∈ K := by
    have e := pow_mem m 2
    rw [mul_pow, ← pow_mul, eq] at e
    have a := K.div_mem e (K.intCast_mem N)
    rwa [mul_div_cancel_right₀ _ nz] at a
  have tors := twistScalar_isOfFinOrder ℂ r ρ (Vafa.simpleTwist_isOfFinOrder ℂ r ρ)
  exact (pow_mul (t ρ) 4 4).trans (pow_four_of_mem_gaussian tors.pow mem)

/-- Proposition 4.12. Any nontransparent ordinary simple suffices. -/
theorem nontransparent_case {i : L} (hi : i ≠ ρ) (nt : ¬ (Z).mem i) :
    κ = 0 ∧ fusionGlobalFPDim (C := C) ℂ = 2 * (N : ℝ) ∧ t ρ ^ 16 = 1 := by
  have zero := h.kappa_eq_zero hi nt
  refine ⟨zero, ?_, h.twist_pow_sixteen r zero⟩
  have e := h.quadratic
  rw [zero, Nat.cast_zero, zero_mul, zero_add, h.mass] at e
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl L)]
  change (∑ i : L, fusionFPDim ℂ i.rep ^ 2) = _
  rw [← sum_erase_add _ _ (mem_univ ρ), h.mass, e, two_mul]

theorem non_tannakian_case (S : ClosedSimpleClasses ℂ C) (mem : ∀ i, S.mem i ↔ i ≠ ρ) :
    letI := S.fusionCategory
    letI := inheritedSymmetry S (h.symmetric_complement S mem)
    ¬ IsTannakian ℂ S.Category →
      S ≤ S.centralizer ∧ κ = 0 ∧ fusionGlobalFPDim (C := C) ℂ = 2 * (N : ℝ) ∧ t ρ ^ 16 = 1 := by
  intro nt
  have nle : ¬ S ≤ (Z) := mt (h.complement_tannakian_iff S mem).mpr nt
  have ne : ¬ ∀ i, S.mem i → (Z).mem i := fun e => nle (fun ⦃i⦄ => e i)
  push Not at ne
  obtain ⟨i,hi,ni⟩ := ne
  exact ⟨h.symmetric_complement S mem, h.nontransparent_case r ((mem i).mp hi) ni⟩

end CatLib.IsNearIntegralAt
