/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:04:01 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Twists
public import CatLib.Modular.RibbonModularRelation

/-! # Balancing for the exceptional simple

For a central complement the exceptional Hopf-link character satisfies
the same quadratic as the ribbon dimension. If those two characters agree,
balancing forces the whole category to be symmetric.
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


open scoped ComplexConjugate

theorem exceptional_balancing (central : ∀ i, i ≠ ρ → (Z).mem i) :
    t ρ ^ 2 * r.sMatrix ℂ ρ ρ = N + (κ : ℂ) * (t ρ * x) := by
  rw [sq, sMatrix_balancing_sum]
  simp_rw [mul_assoc, ribbonTrace_id_eq_ribbonSimpleDimension]
  apply h.square_sum (fun i => t i * ribbonSimpleDimension r i)
  intro i hi
  rw [(h.transparent_iff_twist r hi).mp (central i hi), one_mul,
    simpleDimension_pivotal, h.pivotal_dimension _ hi]

theorem exceptional_entry (central : ∀ i, i ≠ ρ → (Z).mem i) :
    r.sMatrix ℂ ρ ρ = x ^ 2 ∨ r.sMatrix ℂ ρ ρ = -(N : ℂ) := by
  let f (i : L) := hopfLinkCharacter r ρ (GrothendieckRing.of i.rep)
  have nz : x ≠ 0 := ribbonSimpleDimension_ne_zero r ρ
  have ordinary (i : L) (hi : i ≠ ρ) : f i = d i := by
    have c := ((central i hi) ρ.rep trivial).symm
    unfold f
    rw [hopfLinkCharacter_simple, r.sMatrix_of_centralizes ℂ ρ i c,
      ribbonTrace_id_eq_pivotalDimension, h.pivotal_dimension _ hi, mul_div_cancel_left₀ _ nz]
  have e : f ρ * f ρ = (N : ℂ) + (κ : ℂ) * f ρ :=
    (hopfCharacter_product r ρ ρ ρ).trans (h.square_sum f ordinary)
  have link : r.sMatrix ℂ ρ ρ = f ρ * x := by
    unfold f
    rw [hopfLinkCharacter_simple, ribbonTrace_id_eq_ribbonSimpleDimensionOver,
      div_mul_cancel₀ _ nz]
  have rel : (f ρ - x) * (f ρ + x - κ) = 0 := by
    linear_combination e - h.ribbon_quadratic r
  rcases mul_eq_zero.mp rel with a | a
  · left
    rw [link, sub_eq_zero.mp a, sq]
  · right
    rw [link]
    linear_combination x * a - h.ribbon_quadratic r

theorem central_of_twist_square (central : ∀ i, i ≠ ρ → (Z).mem i)
    (sq_one : t ρ ^ 2 = 1) (cond : κ = 0 ∨ t ρ = 1) : (Z).mem ρ := by
  apply (h.transparent_iff _).mpr
  have id : r.θ.hom.app (ρ.rep ⊗ ρ.rep) = 𝟙 _ := by
    apply Semisimple.map_ext_simple (𝟭 C) (X := ρ.rep ⊗ ρ.rep)
      (IsMultifusionCategory.semisimple (k := ℂ) _)
    intro i f
    change i.rep ⟶ ρ.rep ⊗ ρ.rep at f
    change f ≫ r.θ.hom.app _ = f ≫ 𝟙 (ρ.rep ⊗ ρ.rep)
    by_cases zero : f = 0
    · simp [zero]
    have trivialTwist : t i = 1 := by
      by_cases hi : i = ρ
      · subst i
        exact cond.resolve_left (Nat.ne_of_gt
          (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,zero⟩))
      exact (h.transparent_iff_twist r hi).mp (central i hi)
    have nat := r.θ.hom.naturality f
    change f ≫ _ = r.θ.hom.app i.rep ≫ f at nat
    rw [nat, ← twistScalar_smul_id ℂ r i, trivialTwist, one_smul]
    simp
  rw [r.tensor, ← twistScalar_smul_id ℂ r ρ] at id
  rw [sq] at sq_one
  simpa [Centralizes, MonoidalCategory.tensorHom_def, Linear.comp_smul, smul_smul, sq_one] using id

theorem exceptional_entry_nonsymmetric (central : ∀ i, i ≠ ρ → (Z).mem i)
    (ns : ¬ ∀ X Y : C, Centralizes X Y) : r.sMatrix ℂ ρ ρ = -(N : ℂ) := by
  refine (h.exceptional_entry r central).resolve_left ?_
  intro e
  apply ns
  apply h.exceptional_transparent_iff.mp
  have b := h.exceptional_balancing r central
  rw [e] at b
  have factor : (t ρ - 1) * (t ρ * x ^ 2 + N) = 0 := by
    linear_combination b - t ρ * h.ribbon_quadratic r
  rcases mul_eq_zero.mp factor with trivialT | eq
  · exact h.central_of_twist_square r central (by rw [sub_eq_zero.mp trivialT, one_pow])
      (.inr (sub_eq_zero.mp trivialT))
  have rev := congrArg (starRingEnd ℂ) eq
  have real : conj x = x := ribbonSimpleDimension_real r ρ
  rw [map_add, map_mul, map_pow, real, map_intCast, map_zero,
    ← Complex.inv_eq_conj (ribbonTwist_norm_one r ρ)] at rev
  have nz : x ≠ 0 := ribbonSimpleDimension_ne_zero r ρ
  have inv : t ρ = (t ρ)⁻¹ := mul_right_cancel₀ (pow_ne_zero 2 nz)
    (add_right_cancel (eq.trans rev.symm))
  have sq_one : t ρ ^ 2 = 1 := by
    exact (sq _).trans ((congrArg (t ρ * ·) inv).trans
      (mul_inv_cancel₀ (show t ρ ≠ 0 from (Vafa.twistUnit ℂ r ρ).ne_zero)))
  apply h.central_of_twist_square r central sq_one
  have prod : (κ : ℂ) * (t ρ - 1) * x = 0 := by
    rw [sq_one, one_mul] at b
    linear_combination h.ribbon_quadratic r - b
  simpa [nz, sub_eq_zero] using prod

theorem twist_relation (central : ∀ i, i ≠ ρ → (Z).mem i)
    (ns : ¬ ∀ X Y : C, Centralizes X Y) :
    (N : ℂ) * (t ρ + (t ρ)⁻¹) = -(κ : ℂ) * x := by
  have b := h.exceptional_balancing r central
  rw [h.exceptional_entry_nonsymmetric r central ns] at b
  have nz : t ρ ≠ 0 := (Vafa.twistUnit ℂ r ρ).ne_zero
  apply mul_left_cancel₀ nz
  linear_combination -b + (N : ℂ) * mul_inv_cancel₀ nz

end CatLib.IsNearIntegralAt
