/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:39:42 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Center.Exhaustion
public import CatLib.CategoryTheory.Monoidal.Centralizer.Closure

/-! # Lagrangian subgroups and commuting central objects -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory MonoidalCategory Label FusionChannels IsSymmetricBicharacter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
variable {A : Type} [AddCommGroup A] (χ : A → A → ℂˣ) (H : AddSubgroup A)

/-- Equality with the orthogonal subgroup for χ. -/
def Lagrangian : Prop := ∀ x, x ∈ H ↔ ∀ y ∈ H, χ x y = 1

variable {χ H} [Fintype A] [Fintype H]

theorem Lagrangian.card [IsNondegenerateBicharacter χ] (h : Lagrangian χ H) :
    Fintype.card A = Fintype.card H ^ 2 := by
  have row (a : A) : (∑ y : H, (χ a y.val : ℂ)) =
      if a ∈ H then (Fintype.card H : ℂ) else 0 := by
    split
    · next ha => simp [fun y : H => (h a).mp ha _ y.property]
    · next ha =>
      by_contra nz
      apply ha
      apply (h a).mpr
      intro y hy
      let b : H := ⟨y,hy⟩
      apply Units.ext
      apply mul_left_cancel₀ nz
      rw [Finset.sum_mul,Units.val_one,mul_one]
      simp_rw [← Units.val_mul,← map_add_right (χ := χ)]
      exact Equiv.sum_comp (Equiv.addRight b) (fun a : H => (χ _ a.val : ℂ))
  have col (y : H) : (∑ a : A, (χ a y.val : ℂ)) = if y = 0 then (Fintype.card A : ℂ) else 0 := by
    rw [sum_bicharacter_left_eq_ite (χ := χ)]
    simp
  have t : (∑ a : A, ∑ y : H, (χ a y.val : ℂ)) = Fintype.card A := by
    rw [Finset.sum_comm]
    simp [col]
  simp_rw [row] at t
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ H)] at t
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun x : {a : A // a ∉ H} =>
    if x.val ∈ H then (Fintype.card H : ℂ) else 0) (fun x _ => ite_eq_right x.property)] at t
  simp only [ite_eq_left (Subtype.property _)] at t
  have e : (Fintype.card H : ℂ)^2 = Fintype.card A := by
    simpa [sq,← Nat.card_eq_fintype_card] using t
  exact_mod_cast e.symm

namespace EvenData
variable [DecidableEq A] (τ : ℂ) [IsParameterPair χ τ]
    (P Q : EvenData χ) (h : Lagrangian χ H)

omit [Fintype H] in
include h in
theorem centralizes (p : P.S ⊆ H) (q : Q.S ⊆ H) : Centralizes (P.object τ) (Q.object τ) := by
  apply Center.ext
  change P.crossing.cross Q.crossing.carrier ≫ Q.crossing.cross P.crossing.carrier =
    𝟙 ((rules A).tensor P.crossing.carrier Q.crossing.carrier)
  apply (rules A).tensor_hom_ext
  rintro a b c ⟨⟩ x y
  by_cases ha : a ∈ P.crossing.support
  · by_cases hb : b ∈ Q.crossing.support
    · rw [← P.crossing.span a x,← Q.crossing.span b y]
      simp only [map_smul,LinearMap.smul_apply,component_comp,component_id]
      obtain ⟨u,hu,rfl⟩ := ha
      obtain ⟨v,hv,rfl⟩ := hb
      have hp : grp u ∈ P.crossing.support := ⟨_,hu,rfl⟩
      have hq : grp v ∈ Q.crossing.support := ⟨_,hv,rfl⟩
      rw [P.crossing.cross_v _ _ _ _ hp]
      have r : P.crossing.R (grp u) (grp v) c = 1 :=
        congrArg Units.val ((h _).mp (p (P.closed _ hu)) _ (q hv))
      have s : Q.crossing.R (grp v) (P.crossing.σ (grp v) (grp u)) c = 1 :=
        congrArg Units.val ((h _).mp (q (Q.closed _ hv)) _ (p hu))
      rw [r,one_smul,Q.crossing.cross_v _ _ _ _ hq,s,one_smul]
      rfl
    · simp [Q.crossing.off hb y]
  · simp [P.crossing.off ha x]

end EvenData
end CatLib.TambaraYamagami
