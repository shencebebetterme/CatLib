/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:27:31 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.Squarefree
public import CatLib.FusionCategory.Center.CharacterConstituents
public import CatLib.FusionRing.CharacterOrthogonality

/-! # A reciprocal bound for partial families of characters -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C

theorem cross_character (χ ψ : GrothendieckRing C →+* ℂ) :
    ∑ i : L, χ (GrothendieckRing.of i.rep) * conj (ψ (GrothendieckRing.of i.rep)) =
      if χ = ψ then dualCodegree χ else 0 := by
  simp_rw [← character_dual_eq_conjugate]
  split_ifs with h
  · subst ψ; rfl
  let R := fusionBasedRingData (C:=C) ℂ
  let E := (fusionCategorification (C:=C) ℂ).ringEquiv
  have ne : χ.comp E.toRingHom ≠ ψ.comp E.toRingHom := by
    intro he
    apply h
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := E.surjective x
    exact DFunLike.congr_fun he a
  rw [← R.character_orthogonality _ _ ne]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq (j : L) : E (R.basis j) = GrothendieckRing.of j.rep :=
    (fusionCategorification (C:=C) ℂ).on_basis j
  let := simple_rightDual ℂ i.rep
  change _ = χ (E (R.basis i)) * ψ (E (R.basis (R.dual i)))
  rw [eq,eq]
  exact congrArg (fun x => χ (GrothendieckRing.of i.rep) * ψ x)
    (GrothendieckRing.of_iso (SimpleClass.repOfIso (i.repᘁ : C))).symm

/-- Bessel's inequality at the unit for any partial family, without
commutativity of the Grothendieck ring. -/
theorem character_bound {J : Type*} [Fintype J] (χ : J → GrothendieckRing C →+* ℂ)
    (inj : Function.Injective χ) (w : J → ℝ) (p : ℕ)
    (eq : ∀ j, (w j:ℂ)*dualCodegree (χ j) = p) :
    ∑ j, w j ≤ p := by
  let v (i : L) := ∑ j, (w j:ℂ)*χ j (GrothendieckRing.of i.rep)
  have col (j : J) : ∑ i : L, v i * conj (χ j (GrothendieckRing.of i.rep)) = p := by
    unfold v
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [← Finset.mul_sum,cross_character,ite_eq_left rfl,eq]
    · intro k _ ne
      rw [← Finset.mul_sum,cross_character,ite_eq_right (inj.ne ne),mul_zero]
  have mass : ∑ i, ‖v i‖^2 = (∑ j, w j) * p := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,Complex.ofReal_sum,
      Finset.sum_mul]
    simp_rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    have vc (i : L) : conj (v i) = ∑ j, (w j:ℂ)*conj (χ j (GrothendieckRing.of i.rep)) := by
      simp [v]
    simp only [vc,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← col j,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm ..
  let u := fusionUnitClass (C:=C) ℂ
  have vac : v u = (↑(∑ j,w j):ℂ) := by
    have e : GrothendieckRing.of u.rep = 1 :=
      by rw [GrothendieckRing.of_iso (fusionUnitClassRepIso (C := C) ℂ)];simp
    simp [v,e]
  have le := Finset.single_le_sum (f := fun i => ‖v i‖^2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ u)
  rw [vac,mass,Complex.norm_real,Real.norm_eq_abs,sq_abs] at le
  nlinarith

end CatLib.Codegree
