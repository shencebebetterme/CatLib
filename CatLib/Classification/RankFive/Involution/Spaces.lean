/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:33:11 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Rows

/-!
# The two character spaces for an involution

Restriction to the three or two independent columns in each sector is
injective on its span. This gives the sector sizes without constructing
individual characters or adjoining roots of a polynomial.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit
open CategoryTheory MonoidalCategory CharacterProjector
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (o : InvolutionOrbit C)
local notation "R" => (GrothendieckRing C →+* ℂ)

section Restrict
variable {J : Type*} [Fintype J] (χ : J → GrothendieckRing C →+* ℂ)
    (inj : Function.Injective χ)

include inj in
private theorem restrict_independent {n : ℕ} (a : Fin n → Fin 5)
    (recover : ∀ k, ∃ j z, ∀ i, o.entry (χ i) k = z * o.entry (χ i) (a j)) :
    LinearIndependent ℂ (fun i j => o.entry (χ i) (a j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c rel i
  apply Fintype.linearIndependent_iff.mp (Codegree.independent_rows χ inj) c _ i
  funext l
  obtain ⟨k,rfl⟩ := o.label.surjective l
  obtain ⟨j,z,hz⟩ := recover k
  have h : ∑ r, c r * o.entry (χ r) (a j) = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun rel j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  change ∑ r, c r * o.entry (χ r) k = 0
  simp_rw [hz,mul_left_comm _ z]
  rw [← Finset.mul_sum,h,mul_zero]

include inj in
theorem positive_independent (pos : ∀ i, o.Positive (χ i)) :
    LinearIndependent ℂ (fun i j => o.entry (χ i) (![0,3,2] j)) := by
  apply o.restrict_independent χ inj
  intro k
  fin_cases k
  · exact ⟨0,1,fun i => (one_mul _).symm⟩
  · exact ⟨0,1,fun i => (pos i).trans ((o.entry_unit _).symm.trans (one_mul _).symm)⟩
  · exact ⟨2,1,fun i => (one_mul _).symm⟩
  · exact ⟨1,1,fun i => (one_mul _).symm⟩
  · exact ⟨1,1,fun i => (o.entry_pair (pos i)).trans (one_mul _).symm⟩

include inj in
theorem negative_independent (neg : ∀ i, ¬ o.Positive (χ i)) :
    LinearIndependent ℂ (fun i j => o.entry (χ i) (![0,3] j)) := by
  apply o.restrict_independent χ inj
  intro k
  fin_cases k
  · exact ⟨0,1,fun i => (one_mul _).symm⟩
  · exact ⟨0,-1,fun i => (o.entry_negative (neg i)).trans
      ((mul_one (-1 : ℂ)).symm.trans (congrArg ((-1 : ℂ) * ·) (o.entry_unit _).symm))⟩
  · exact ⟨0,0,fun i => (o.entry_neg_fixed (neg i)).trans (zero_mul _).symm⟩
  · exact ⟨1,1,fun i => (one_mul _).symm⟩
  · exact ⟨1,-1,fun i => (o.entry_neg_pair (neg i)).trans (neg_one_mul _).symm⟩

end Restrict

/-- The two sign sectors have dimensions three and two. -/
theorem sector_sizes [Fintype (GrothendieckRing C →+* ℂ)] (full : Fintype.card R = 5) :
    Fintype.card {χ : R // o.Positive χ} = 3 ∧
      Fintype.card {χ : R // ¬ o.Positive χ} = 2 := by
  have p : Fintype.card {χ : R // o.Positive χ} ≤ 3 := by
    simpa using (o.positive_independent (fun i : {χ : R // o.Positive χ} => i.val)
      Subtype.val_injective (fun i => i.property)).fintype_card_le_finrank
  have n : Fintype.card {χ : R // ¬ o.Positive χ} ≤ 2 := by
    simpa using (o.negative_independent (fun i : {χ : R // ¬ o.Positive χ} => i.val)
      Subtype.val_injective (fun i => i.property)).fintype_card_le_finrank
  rw [Fintype.card_subtype_compl] at n ⊢
  omega

/-- A linear relation on three different positive rows vanishes
coefficientwise. In particular its constant term must vanish. -/
theorem positive_linear_relation (χ : Fin 3 → R) (inj : Function.Injective χ)
    (pos : ∀ i, o.Positive (χ i)) {a b c : ℂ}
    (h : ∀ i, a + b * o.entry (χ i) 3 + c * o.entry (χ i) 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have span := (o.positive_independent χ inj pos).span_eq_top_of_card_eq_finrank' (by simp)
  have all (v : Fin 3 → ℂ) : a * v 0 + b * v 1 + c * v 2 = 0 := by
    have mem : v ∈ Submodule.span ℂ
        (Set.range fun i j => o.entry (χ i) (![0,3,2] j)) := by rw [span]; trivial
    induction mem using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      change a * o.entry (χ i) 0 + b * o.entry (χ i) 3 + c * o.entry (χ i) 2 = 0
      rw [o.entry_unit,mul_one,h]
    | zero => simp
    | add v w _ _ hv hw =>
      simp only [Pi.add_apply]
      linear_combination hv + hw
    | smul z v _ hv =>
      simp only [Pi.smul_apply,smul_eq_mul]
      linear_combination z * hv
  exact ⟨by simpa using all ![1,0,0],by simpa using all ![0,1,0],by simpa using all ![0,0,1]⟩

end CatLib.RankFive.InvolutionOrbit
