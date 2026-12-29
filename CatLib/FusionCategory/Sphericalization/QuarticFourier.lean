/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:51:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FPCodegree
public import CatLib.FusionCategory.Sphericalization.DimensionFieldConductor
import CatLib.NumberTheory.SmallRealConductors
import CatLib.NumberTheory.QuarticFourier

/-! # The quartic Fourier mode of an ordinary formal codegree

On a four-element orbit we use the character taking successive values
`1, I, -1, -I`. Its pullback is even and has conductor at least fifteen.
The four distinct ordinary characters contribute the same weight to the
intrinsic conductor inequality. For a totally real orbit this weight is a
sum of squares of differences between opposite conjugates.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

namespace CatLib.IntrinsicSphericalization
open FusionCenter CharacterProjector InducedUnit BalancedCover
attribute [local instance] centerRigid

private theorem injective_four_orbit {K : Type*} [Field K] [Algebra ℚ K]
    {g : K ≃ₐ[ℚ] K} {x : K} (four : g ^ 4 = 1) (moved : g (g x) ≠ x) :
    Function.Injective (fun i : Fin 4 => (g ^ i.val) x) := by
  have h1 : g x ≠ x := fun h => moved ((congrArg g h).trans h)
  have h3 : g (g (g x)) ≠ x := by
    intro h
    have t := congrArg (fun a : K ≃ₐ[ℚ] K => a x) four
    simp [pow_succ', AlgEquiv.mul_apply] at t
    exact h1 ((congrArg g h).symm.trans t)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ', AlgEquiv.mul_apply, h1, h1.symm, moved, moved.symm, h3, h3.symm]

private theorem reduce_four {G : Type*} [Monoid G] {g : G} (four : g ^ 4 = 1) (n : ℕ) :
    g ^ (n%4) = g ^ n := by
  calc
    _ = g ^ (n % 4 + 4 * (n / 4)) := by rw [pow_add,pow_mul,four,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "K" => dimensionField C
local notation "G" => ((dimensionField C) ≃ₐ[ℚ] (dimensionField C))

/-- Galois conjugate codegrees have the same Fourier weight. -/
theorem dimensionFieldFourierWeight_conjugate (η : G →* ℂˣ) (a : G) (d : K) :
    dimensionFieldFourierWeight C η (a d) = dimensionFieldFourierWeight C η d := by
  let := dimensionField_finite C
  let := Fintype.ofFinite G
  have unit : ‖(η a : ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := orderOf a)
    · rw [← Units.val_pow_eq_pow_val,← map_pow,pow_orderOf_eq_one,map_one,Units.val_one]
    · exact (isOfFinOrder_of_finite a).orderOf_pos.ne'
  dsimp only [dimensionFieldFourierWeight]
  have shift : (∑ g : G, (η g : ℂ) * (g d : ℂ)⁻¹) =
      (∑ g : G, (η g : ℂ) * (g (a d) : ℂ)⁻¹) * (η a : ℂ) := by
    rw [← Equiv.sum_comp (Equiv.mulRight a),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    change (η (g * a) : ℂ) * ((g * a) d : ℂ)⁻¹ = _
    rw [map_mul,Units.val_mul,AlgEquiv.mul_apply,mul_right_comm]
  rw [shift,norm_mul,unit,mul_one]

/-- Applying the conductor inequality to a family of ordinary characters
and a quartic character of the dimension field. No signed sector is needed. -/
theorem ordinary_quartic_conductor_bound {O : Type*} [Fintype O]
    (χ : O ↪ (GrothendieckRing C →+* ℂ)) (η : G →* ℂˣ)
    (quartic : ∀ a, (η a)^4 = 1) (faithful : ∃ a, (η a)^2 ≠ 1) :
    2 * (∑ o, dimensionFieldFourierWeight C η
      ⟨dualCodegree (χ o),ordinaryCodegree_conjugate_mem_dimensionField (χ o) 1⟩) ≤
    4 * (Module.finrank ℚ K : ℝ) / 15 := by
  let A := Cover C
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  let := fusionCategory_center ℂ A
  let : Finite (SimpleClass (Center A)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center A))
  let ξ := dimensionDirichletCharacter C η
  have val (u) : ξ.toUnitHom u = (η (dimensionGaloisQuotient C u))⁻¹ := by
    apply Units.ext
    rw [MulChar.coe_toUnitHom,Units.val_inv_eq_inv_val]
    exact dimensionDirichletCharacter_apply C η u
  have lower : 15 ≤ ξ.conductor := by
    apply fifteen_le_even_quartic_conductor ξ (dimensionDirichletCharacter_even C η)
    · intro u
      rw [val,inv_pow,quartic,inv_one]
    · obtain ⟨a,h⟩ := faithful
      obtain ⟨u,hu⟩ := dimensionGaloisQuotient_surjective C a
      exact ⟨u,by rw [val,hu,inv_pow,Ne,inv_eq_one];exact h⟩
  let ψ : Empty ↪ (signedGrothendieckRing C →+* ℂ) := Function.Embedding.ofIsEmpty
  have bound := (dimensionField_character_conductor_bounds C χ ψ η).1
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * (Module.finrank ℚ K : ℝ))
    (by norm_num : (0:ℝ)<15) (show (15:ℝ) ≤ ξ.conductor by exact_mod_cast lower))
  simpa only [Finset.univ_eq_empty,Finset.sum_empty,zero_add] using bound

/-- A four-cycle of conjugates of an ordinary codegree in a quartic
dimension field satisfies the conductor-fifteen bound. -/
theorem quartic_codegree_fourier_bound (χ : GrothendieckRing C →+* ℂ)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (deg : Module.finrank ℚ K = 4)
    (move : σ (σ (dualCodegree χ)⁻¹) ≠ (dualCodegree χ)⁻¹) :
    let x (n : ℕ) := (σ ^ n) (dualCodegree χ)⁻¹
    ((x 0).re - (x 2).re)^2 + ((x 1).re - (x 3).re)^2 ≤ (2:ℝ)/15 := by
  let := dimensionField_finite C
  let := dimensionField_isAbelianGalois C
  let := Fintype.ofFinite G
  let d : K := ⟨dualCodegree χ,ordinaryCodegree_conjugate_mem_dimensionField χ 1⟩
  let g : G := σ.restrictNormal K
  have card : Fintype.card G = 4 := by
    rw [Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank,deg]
  have four (a : G) : a ^ 4 = 1 := by rw [← card];exact pow_card_eq_one
  have moved : g (g d) ≠ d := by
    intro h
    apply move
    rw [map_inv₀,map_inv₀]
    have t := congrArg (fun u : K => (u : ℂ)) h
    simpa only [g,AlgEquiv.restrictNormal_apply,inv_inj] using t
  have inj := injective_four_orbit (four g) moved
  let e : Fin 4 ≃ G := Equiv.ofBijective (fun i : Fin 4 => g ^ i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => inj (congrArg (fun a : G => a d) h),(Fintype.card_fin _).trans card.symm⟩)
  have he (i : Fin 4) : (e i d : ℂ) = (σ ^ i.val) (d : ℂ) := by
    let r := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℂ) K
    change ((r σ ^ i.val) d : ℂ) = _
    rw [← map_pow]
    exact AlgEquiv.restrictNormal_apply K (σ ^ i.val) d
  have law (i j : Fin 4) : e (i+j) = e i * e j := by
    change g ^ (i+j).val = g ^ i.val * g ^ j.val
    rw [Fin.val_add,reduce_four (four g),pow_add]
  obtain ⟨η,hη,transform⟩ := QuarticFourier.cyclic_mode e law
  have faithful : ∃ a, (η a)^2 ≠ 1 := by
    refine ⟨e 1,fun eq => ?_⟩
    have p := congrArg (fun z : ℂˣ => (z : ℂ)) eq
    rw [Units.val_pow_eq_pow_val,hη] at p
    norm_num [Complex.I_sq] at p
  let χ' (i : Fin 4) : GrothendieckRing C →+* ℂ :=
    (σ ^ i.val).toRingEquiv.toRingHom.comp χ
  have val (i : Fin 4) : dualCodegree (χ' i) = (e i d : ℂ) := by
    rw [he]
    change dualCodegree (χ' i) = (σ ^ i.val) (dualCodegree χ)
    exact dualCodegree_comp _ _
  have distinct : Function.Injective χ' := by
    intro i j h
    apply inj
    exact Subtype.ext ((val i).symm.trans ((congrArg dualCodegree h).trans (val j)))
  have w (i : Fin 4) : dimensionFieldFourierWeight C η
      ⟨dualCodegree (χ' i),ordinaryCodegree_conjugate_mem_dimensionField (χ' i) 1⟩ =
      dimensionFieldFourierWeight C η d := by
    exact (congrArg (dimensionFieldFourierWeight C η) (Subtype.ext (val i))).trans
      (dimensionFieldFourierWeight_conjugate η (e i) d)
  have bound := ordinary_quartic_conductor_bound ⟨χ',distinct⟩ η
    (fun a => by rw [← map_pow,four,map_one]) faithful
  dsimp only [Function.Embedding.coeFn_mk] at bound
  rw [Fin.sum_univ_four,w,w,w,w,deg] at bound
  have small : dimensionFieldFourierWeight C η d ≤ (2:ℝ)/15 := by
    norm_num at bound
    linarith
  let x (i : Fin 4) := (σ ^ i.val) ((d : ℂ)⁻¹)
  have real (i : Fin 4) : conj (x i) = x i :=
    dimensionField_conjugates_real C d⁻¹ (σ^i.val)
  have wsum : dimensionFieldFourierWeight C η d = ‖∑ i, (η (e i) : ℂ) * x i‖ ^ 2 := by
    dsimp only [dimensionFieldFourierWeight]
    rw [← Equiv.sum_comp e]
    simp only [he,x,map_inv₀]
  rw [wsum,transform x real] at small
  exact small

end CatLib.IntrinsicSphericalization
