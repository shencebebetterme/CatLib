/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:42:34 +08:00
-/
module

public import CatLib.Classification.RankFive.SmallCodegree

/-! # Arithmetic of sparse character rows

For Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§11, Lemma 11.2 (p. 21), two distinct conjugates together with two
restricted Perron rows require at least four columns. The second Perron
row is chosen to move one particular irrational dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector Codegree InducedUnit Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
open Finset

namespace SmallRow

private theorem detect (χ ψ a b : R) (ca cb c₁ c₂ : ℂ)
    (ne : χ ≠ ψ) (na : a ≠ χ) (nb : b ≠ χ)
    (sum : ∀ i ∈ rowSupport χ,
      c₁ * χ (GrothendieckRing.of i.rep) + c₂ * ψ (GrothendieckRing.of i.rep) +
        ca * a (GrothendieckRing.of i.rep) + cb * b (GrothendieckRing.of i.rep) = 0) :
    c₁ = 0 := by
  have e : ∑ i ∈ rowSupport χ,
      (c₁ * χ (GrothendieckRing.of i.rep) + c₂ * ψ (GrothendieckRing.of i.rep) +
        ca * a (GrothendieckRing.of i.rep) + cb * b (GrothendieckRing.of i.rep)) *
          conj (χ (GrothendieckRing.of i.rep)) = 0 :=
    sum_eq_zero fun i hi => by rw [sum i hi,zero_mul]
  simp only [add_mul,sum_add_distrib,mul_assoc,← Finset.mul_sum,support_pairing,
    ite_true,ite_eq_right (Ne.symm ne),ite_eq_right na,ite_eq_right nb,
    mul_zero,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_right fun z => by
    have p := dualCodegree_positive χ
    rw [z,Complex.zero_re] at p
    exact lt_irrefl _ p

/-- Distinct characters on common support together with two
independent restricted characters require four columns. -/
private theorem four (χ ψ a b : R)
    (same : rowSupport ψ = rowSupport χ)
    (ne : χ ≠ ψ) (na : a ≠ χ) (nb : b ≠ χ) (pa : a ≠ ψ) (pb : b ≠ ψ)
    (j : I) (hj : j ∈ rowSupport χ)
    (diff : a (GrothendieckRing.of j.rep) ≠ b (GrothendieckRing.of j.rep)) :
    4 ≤ (rowSupport χ).card := by
  let f (φ : R) (i : ↥(rowSupport χ)) := φ (GrothendieckRing.of i.val.rep)
  let v : Fin 4 → (↥(rowSupport χ) → ℂ) := ![f χ,f ψ,f a,f b]
  have lin : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c rel k
    have sum (i : I) (hi : i ∈ rowSupport χ) :
        c 0 * χ (GrothendieckRing.of i.rep) + c 1 * ψ (GrothendieckRing.of i.rep) +
        c 2 * a (GrothendieckRing.of i.rep) + c 3 * b (GrothendieckRing.of i.rep) = 0 := by
      simpa [Fin.sum_univ_four,v,f] using congrFun rel ⟨i,hi⟩
    have c₀ := detect χ ψ a b _ _ _ _ ne na nb sum
    have c₁ := detect ψ χ a b (c 2) (c 3) (c 1) (c 0) (Ne.symm ne) pa pb
      (fun i hi => by rw [add_comm (c 1 * _)]; exact sum i (same ▸ hi))
    have h := sum o (unit_mem_rowSupport χ)
    simp only [row_unit,c₀,c₁,mul_one,zero_add] at h
    have h' := sum j hj
    rw [c₀,c₁,zero_mul,zero_mul,zero_add,zero_add] at h'
    have c₂ : c 2 = 0 := by
      apply (mul_eq_zero.mp (show c 2 * (a (GrothendieckRing.of j.rep) -
          b (GrothendieckRing.of j.rep)) = 0 from ?_)).resolve_right (sub_ne_zero.mpr diff)
      linear_combination h' - b (GrothendieckRing.of j.rep) * h
    have c₃ : c 3 = 0 := by simpa only [c₂,zero_add] using h
    fin_cases k
    · exact c₀
    · exact c₁
    · exact c₂
    · exact c₃
  simpa only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] using
    lin.fintype_card_le_finrank

private theorem perron_move
    (rank : Fintype.card (SimpleClass C) = 5)
    (perfect : Subsingleton (Skeleton C)ˣ)
    (deg : 2 ≤ Module.finrank ℚ (dimensionField C))
    (i : I) (hi : i ≠ o) :
    ∃ τ : G, d (GrothendieckRing.of i.rep) ≠ τ (d (GrothendieckRing.of i.rep)) := by
  by_contra! h
  obtain ⟨a,eq⟩ := integer_of_fixed_complex (grothendieck_character_isIntegral d
    (GrothendieckRing.of i.rep)) (fun τ => (h τ).symm)
  rw [RingHom.comp_apply,fusionFPCharacter_of] at eq
  change (a : ℂ) = (fusionFPDim ℂ i.rep : ℂ) at eq
  exact perfect_irrational_of_degree rank perfect deg i hi ⟨a,by exact_mod_cast eq⟩

theorem integral_of_sparse
    (rank : Fintype.card (SimpleClass C) = 5)
    (perfect : Subsingleton (Skeleton C)ˣ)
    (deg : 2 ≤ Module.finrank ℚ (dimensionField C))
    (χ : R) {n : ℕ} (h : dualCodegree χ = n) (small : n ≤ 4)
    (size : (rowSupport χ).card ≤ 3) : isIntegralRow χ := by
  have ne := not_perron rank χ h small
  obtain ⟨j,hj,nj⟩ := nonunit χ ne
  obtain ⟨τ,move⟩ := perron_move rank perfect deg j nj
  have sep (φ : R) (hf : dualCodegree φ = n) : τ.toRingHom.comp d ≠ φ := by
    rintro rfl
    rw [dualCodegree_comp] at hf
    apply not_perron rank d _ small rfl
    exact τ.injective (hf.trans (map_natCast τ n).symm)
  have fixed (σ : G) : σ.toRingHom.comp χ = χ := by
    by_contra nχ
    have orbit := comp_mem_rowOrbit χ σ
    have val := codegree_eq_of_mem_orbit orbit h
    have bound := four χ _ d (τ.toRingHom.comp d) (rowSupport_eq orbit)
      (Ne.symm nχ) (Ne.symm ne) (sep χ h) (Ne.symm (not_perron rank _ val small))
      (sep _ val) j hj move
    omega
  intro i
  obtain ⟨a,ha⟩ := integer_of_fixed_complex (grothendieck_character_isIntegral χ
    (GrothendieckRing.of i.rep)) (fun σ => DFunLike.congr_fun (fixed σ) _)
  exact ⟨a,ha.symm⟩

end SmallRow
end CatLib.RankFive
