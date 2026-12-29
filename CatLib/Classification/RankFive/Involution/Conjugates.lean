/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:35:14 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Spaces
public import CatLib.FusionCategory.Frobenius.FPCodegree

/-!
# The Perron row cannot have a cubic orbit

If three positive characters were cycled, the square of this
permutation would still cycle them while fixing the negative sector.
The integral dimension expansion of an induced central object would
force an integral multiple of its codegree to equal six. This avoids
assuming a splitting field for all character values.

Compare S. Palcoux, *Grothendieck rings of complex fusion categories:
rank 5*, hexagon:2611.00986v3, §10, p. 19.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit
open CategoryTheory MonoidalCategory CharacterProjector InducedUnit Frobenius.Tower.OrbitDegree
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (o : InvolutionOrbit C)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)

/-- The Galois conjugate of a character. -/
abbrev twist (σ : G) (χ : R) : R := σ.toRingHom.comp χ

omit [Fintype (SimpleClass C)] in
theorem twist_inj (σ : G) : Function.Injective (twist (C := C) σ) := by
  intro χ ψ q
  exact RingHom.ext (fun x => σ.injective (DFunLike.congr_fun q x))

omit [Fintype (SimpleClass C)] in
theorem positive_twist (σ : G) (χ : R) : o.Positive (twist σ χ) ↔ o.Positive χ :=
  σ.injective.eq_iff' (map_one σ)

omit [Fintype (SimpleClass C)] in
theorem positive_perron : o.Positive (d) := by
  simp [Positive,entry,fusionFPDim_rep_of_invertible ℂ _ o.point]

/-- Squaring a Galois action fixes the negative sector pointwise. -/
theorem negative_fixed (σ : G) {χ : R} (h : ¬ o.Positive χ) :
    twist σ (twist σ χ) = χ := by
  by_cases eq : twist σ χ = χ
  · rw [eq,eq]
  by_contra bad
  have n := (twist_inj σ).ne eq
  let v : Fin 3 → R := ![χ,twist σ χ,twist σ (twist σ χ)]
  have inj : Function.Injective v := by
    intro i j q
    fin_cases i <;> fin_cases j <;> simp [v] at q ⊢ <;> grind only
  have neg : ∀ i, ¬ o.Positive (v i) := by
    intro i
    fin_cases i <;> simp [v,o.positive_twist,h]
  have a := (o.negative_independent v inj neg).fintype_card_le_finrank
  norm_num at a

/-- On three positive rows any orbit not killed by squaring is a cycle
of length three. -/
theorem positive_cycle (σ : G) {χ : R} (h : o.Positive χ)
    (move : twist σ (twist σ χ) ≠ χ) : twist σ (twist σ (twist σ χ)) = χ := by
  by_contra bad
  have n : twist σ χ ≠ χ := fun e => move (by rw [e,e])
  have n' := (twist_inj σ).ne n
  have n'' := (twist_inj σ).ne n'
  have m' := (twist_inj σ).ne move
  let v : Fin 4 → R := ![χ,twist σ χ,twist σ (twist σ χ),twist σ (twist σ (twist σ χ))]
  have inj : Function.Injective v := by
    intro i j q
    fin_cases i <;> fin_cases j <;> simp [v] at q ⊢ <;> grind only
  have pos : ∀ i, o.Positive (v i) := by
    intro i
    fin_cases i <;> simp [v,o.positive_twist,h]
  have a := (o.positive_independent v inj pos).fintype_card_le_finrank
  norm_num at a

/-- Dimensions of all objects lie in the positive integral span of
the three distinct orbit dimensions. -/
theorem dimension_expansion (X : C) :
    ∃ a b c : ℕ, fusionFPDim ℂ X = a + (b : ℝ) * o.w + c * o.z := by
  let N (i : Fin 5) := Module.finrank ℂ ((o.label i).rep ⟶ X)
  refine ⟨N 0 + N 1,N 3 + N 4,N 2,?_⟩
  rw [fusionFPDim_sum_simples,← Equiv.sum_comp o.label,Fin.sum_univ_five]
  rw [fusionFPDim_rep_of_invertible ℂ _ ((o.inv 0).mpr (by decide)),
    fusionFPDim_rep_of_invertible ℂ _ o.point,o.swap_dimension]
  simp only [N,w,z,Nat.cast_add]
  ring

theorem global_expansion :
    ∃ b c : ℕ, fusionGlobalFPDim (C := C) ℂ = 6 + (b : ℝ) * o.w + c * o.z := by
  let p := o.parameters
  refine ⟨2 * (p.n + p.r),2 * p.m + p.l,?_⟩
  have a := o.products
  change p.Products o.w o.z at a
  rw [o.total]
  change 2 + o.z ^ 2 + 2 * o.w ^ 2 = _
  rw [a.xx,a.zz]
  push_cast
  ring

omit [Fintype (SimpleClass C)] in
theorem entry_perron (i : Fin 5) : o.entry (d) i = (fusionFPDim ℂ (o.label i).rep : ℂ) := by
  simp [entry]

private theorem no_three {χ : R} (h : ¬ o.Positive χ)
    {X : C} (obj : (fusionFPDim ℂ X : ℂ) = D / dualCodegree χ)
    (τ : Fin 3 → G) (fix : ∀ i, τ i (dualCodegree χ) = dualCodegree χ)
    (inj : Function.Injective fun i => twist (τ i) (d)) : False := by
  obtain ⟨a,b,c,q⟩ := o.dimension_expansion X
  obtain ⟨b',c',q'⟩ := o.global_expansion
  have nz : dualCodegree χ ≠ 0 := fun hz =>
    (dualCodegree_positive χ).ne' (congrArg Complex.re hz)
  have e := (eq_div_iff nz).mp obj
  rw [q,q'] at e
  push_cast at e
  have pos (i) : o.Positive (twist (τ i) (d)) :=
    (o.positive_twist _ _).mpr o.positive_perron
  have rel (i : Fin 3) :
      (a * dualCodegree χ - 6) +
        (b * dualCodegree χ - b') * o.entry (twist (τ i) (d)) 3 +
        (c * dualCodegree χ - c') * o.entry (twist (τ i) (d)) 2 = 0 := by
    have w3 : o.entry (twist (τ i) (d)) 3 = τ i (o.w : ℂ) := congrArg (τ i) (o.entry_perron 3)
    have z2 : o.entry (twist (τ i) (d)) 2 = τ i (o.z : ℂ) := congrArg (τ i) (o.entry_perron 2)
    rw [w3,z2]
    have eq := congrArg (τ i) e
    simp only [map_add,map_mul,map_natCast,map_ofNat,fix] at eq
    linear_combination eq
  have z := (o.positive_linear_relation _ inj pos rel).1
  exact o.six_ne_negative h a (sub_eq_zero.mp z).symm

include o in
/-- The orbit of the dimension character under a single automorphism
has length at most two. -/
theorem perron_square [Fintype (GrothendieckRing C →+* ℂ)] (full : Fintype.card R = 5)
    (obj : ∀ χ : R, ∃ X : C, (fusionFPDim ℂ X : ℂ) = D / dualCodegree χ)
    (σ : G) : twist σ (twist σ (d)) = (d) := by
  by_contra move
  obtain ⟨⟨χ,h⟩⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card {χ : R // ¬ o.Positive χ} by rw [(o.sector_sizes full).2]; decide)
  obtain ⟨X,hX⟩ := obj χ
  have fix : (σ * σ) (dualCodegree χ) = dualCodegree χ := by
    have q := congrArg dualCodegree (o.negative_fixed σ h)
    rw [twist,twist,dualCodegree_comp,dualCodegree_comp] at q
    exact q
  have cyc := o.positive_cycle σ o.positive_perron move
  let τ : Fin 3 → G := ![1,σ * σ,(σ * σ) * (σ * σ)]
  apply o.no_three h hX τ
  · intro i
    fin_cases i
    · rfl
    · exact fix
    · exact (congrArg (σ * σ) fix).trans fix
  · have eq : twist (τ 2) (d) = twist σ (d) := congrArg (twist σ) cyc
    have pair : twist σ (d) ≠ (d) := fun e => move (by rw [e,e])
    have pair' := (twist_inj σ).ne pair
    have b : twist (τ 1) (d) ≠ twist (τ 0) (d) := move
    have a : twist (τ 2) (d) ≠ twist (τ 0) (d) := eq.trans_ne pair
    have c : twist (τ 1) (d) ≠ twist (τ 2) (d) := pair'.trans_eq eq.symm
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> grind only

end CatLib.RankFive.InvolutionOrbit
