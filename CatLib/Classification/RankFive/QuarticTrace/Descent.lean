/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:36:16 +08:00
-/
module

public import CatLib.Analysis.UnitMean
public import CatLib.Classification.RankFive.QuarticMoments
public import CatLib.Classification.RankFive.QuarticTrace.Input

/-!
# Trace and norm of the four conjugate ratios

The embedding order is immaterial here. The integral signed character
order gives congruences modulo the complementary signed codegree.
The norm is a positive integer, so equality in the mean inequality
would contradict separation of the four conjugates.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
  CharacterProjector InducedUnit BalancedCover CentralInvolution SphericalCharacter
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

variable [Fintype (SimpleClass (Cover C))]
variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "L" => dimensionField C
local notation "Γ" => (dimensionField C ≃ₐ[ℚ] dimensionField C)

variable {γ : G}

open QuarticTrace
namespace QuarticDeficit
variable (p : QuarticDeficit C γ)

theorem represents.natural {p : QuarticDeficit C γ} {x : ℝ} {m : ℕ}
    (h : p.represents x m) (pos : 0 < x) (fixed : ∀ τ : G, τ (x : ℂ) = (x : ℂ)) :
    ∃ n : ℕ, 0 < n ∧ x = n ∧ n ≡ m [MOD p.b] := by
  have int : IsIntegral ℤ (x : ℂ) := by
    obtain ⟨z,hz,_⟩ := h
    rw [← hz]
    exact signed_character_integral C _ _
  obtain ⟨n,hn,eq⟩ := nat_of_fixed_real pos int fixed
  exact ⟨n,hn,eq,h.congruence eq⟩

theorem ratio_norm (w : Fin 4 ≃ Γ) :
    ∃ t : ℕ, 0 < t ∧ ∏ i, p.ratio (w i) = t ∧ t ≡ p.r^4 [MOD p.b] := by
  let := Fintype.ofFinite Γ
  have h : p.represents (∏ i, p.ratio (w i)) (p.r^4) := by
    rw [Fin.prod_univ_four,show p.r^4 = p.r*p.r*p.r*p.r by ring]
    exact (((p.represents_ratio _).mul (p.represents_ratio _)).mul
      (p.represents_ratio _)).mul (p.represents_ratio _)
  apply h.natural (Finset.prod_pos fun i _ => p.ratio_pos _)
  intro τ
  rw [Equiv.prod_comp w p.ratio,Complex.ofReal_prod,map_prod]
  simp only [p.ratio_automorphism]
  exact Equiv.prod_comp (Equiv.mulLeft (τ.restrictNormal L)) (fun g => (p.ratio g : ℂ))

theorem ratio_trace (w : Fin 4 ≃ Γ) :
    ∃ t : ℕ, 4 < t ∧ ∑ i, p.ratio (w i) = t ∧ t ≡ 4*p.r [MOD p.b] := by
  let := Fintype.ofFinite Γ
  have h : p.represents (∑ i, p.ratio (w i)) (4*p.r) := by
    rw [Fin.sum_univ_four,show 4*p.r = p.r+p.r+p.r+p.r by ring]
    exact (((p.represents_ratio _).add (p.represents_ratio _)).add
      (p.represents_ratio _)).add (p.represents_ratio _)
  have pos := Finset.sum_pos (s := Finset.univ)
    (fun (i : Fin 4) _ => p.ratio_pos (w i)) Finset.univ_nonempty
  have fixed (τ : G) : τ ((∑ i, p.ratio (w i) : ℝ) : ℂ) = (∑ i, p.ratio (w i) : ℝ) := by
    rw [Equiv.sum_comp w p.ratio,Complex.ofReal_sum,map_sum]
    simp only [p.ratio_automorphism]
    exact Equiv.sum_comp (Equiv.mulLeft (τ.restrictNormal L)) (fun g => (p.ratio g : ℂ))
  obtain ⟨t,_,eq,mod⟩ := h.natural pos fixed
  refine ⟨t,?_,eq,mod⟩
  obtain ⟨n,hn,prod,_⟩ := p.ratio_norm w
  have one : 1 ≤ ∏ i, p.ratio (w i) := by
    rw [prod]
    exact_mod_cast hn
  obtain ⟨le,uniq⟩ := card_le_sum_of_one_le_prod Finset.univ _ (fun i _ => p.ratio_pos (w i)) one
  have lt := lt_of_le_of_ne le (fun e => (show (0 : Fin 4) ≠ 1 by decide)
    (w.injective (p.ratio_injective ((uniq e 0 (by simp)).trans (uniq e 1 (by simp)).symm))))
  rw [eq,Finset.card_univ,Fintype.card_fin] at lt
  exact_mod_cast lt

theorem trace_data (w : Fin 4 ≃ Γ) (base : w 0 = 1) :
    ∃ t : ℕ, TraceData p.a p.b p.r t (p.weight ∘ w) (p.ratio ∘ w) := by
  let := Fintype.ofFinite Γ
  obtain ⟨t,ht,tr,mod⟩ := p.ratio_trace w
  refine ⟨t,p.low,p.product,p.positive,ht,tr,mod,?_,?_,p.ratio_pos _,
    ?_,p.ratio_injective.comp w.injective⟩
  · exact (Equiv.sum_comp w p.weight).trans p.weight_sum
  · exact (Equiv.sum_comp w (fun g => p.weight g * p.ratio g)).trans p.pair_sum
  · intro i
    simp only [Function.comp_apply,base]
    rcases eq_or_ne (w i) 1 with h | h
    · rw [h]
    exact (p.ratio_strict _ h).le

end QuarticDeficit
end CatLib.RankFive
