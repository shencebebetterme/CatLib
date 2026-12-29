/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:43:15 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticTrace.Invariants
public import CatLib.Classification.RankFive.CyclicQuartic.Exclusion
public import CatLib.Classification.RankFive.Biquadratic.Exclusion

/-!
# Arithmetic exclusion of the two quartic orbits

Starting with a quartic deficit, only the bounds for the signed row
in the relevant order are needed. The four mixed moments enter via
translation on `Fin 4`. See S. Palcoux, *Grothendieck rings of complex
fusion categories, rank 5*, §6.3.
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
local notation "σ" => dimensionFieldLift C

variable {γ : G}

open QuarticTrace
namespace QuarticDeficit
variable (p : QuarticDeficit C γ)

open QuarticFourier

private theorem translate_moment (w : Fin 4 ≃ Γ) {c : Bool}
    (law : ∀ i j, w (quarticMul c i j) = w i * w j) (i : Fin 4) :
    ∃ n : ℕ, ∑ j, p.weight (w j) *
      (p.ratio (w (quarticMul c i j)) - p.ratio (w j)) = n := by
  let := Fintype.ofFinite Γ
  obtain ⟨n,h⟩ := p.mixed (w i)
  refine ⟨n,?_⟩
  simp only [law]
  exact (Equiv.sum_comp w (fun g => p.weight g * (p.ratio (w i*g) - p.ratio g))).trans h

theorem no_klein (w : Fin 4 ≃ Γ) (base : w 0 = 1)
    (law : ∀ i j, w (quarticMul false i j) = w i * w j)
    (order : p.weight (w 0) ≤ p.weight (w 1) ∧ p.weight (w 1) ≤ p.weight (w 2) ∧
      p.weight (w 2) ≤ p.weight (w 3))
    (tie : p.weight (w 2) = p.weight (w 3) → p.ratio (w 3) < p.ratio (w 2))
    (bound : |coeff (p.weight ∘ w) 1| ≤ 708/1000 ∧
      (|coeff (p.weight ∘ w) 2| ≤ 578/1000 ∨ |coeff (p.weight ∘ w) 3| ≤ 578/1000)) :
    False := by
  obtain ⟨t,h⟩ := p.trace_data w base
  refine Biquadratic.Data.impossible ⟨h,order,tie,?_,?_,bound.1,bound.2,
    fun i hi ne => p.coeff_square w law h.trace i hi (.inl rfl) ne,p.klein_product w law⟩
  · obtain ⟨n,eq⟩ := p.translate_moment w law 1
    refine ⟨n,?_⟩
    rw [← eq,Fin.sum_univ_four]
    norm_num [quarticMul]
    ring
  · obtain ⟨n,eq⟩ := p.translate_moment w law 3
    refine ⟨n,?_⟩
    rw [← eq,Fin.sum_univ_four]
    norm_num [quarticMul]
    ring

theorem no_cycle (w : Fin 4 ≃ Γ) (base : w 0 = 1)
    (law : ∀ i j, w (i+j) = w i * w j) (orient : p.ratio (w 3) < p.ratio (w 1))
    (bound : |coeff (p.weight ∘ w) 2| ≤ CyclicQuartic.cutoff p.b ∧
      |p.weight (w 2) - p.weight (w 0) + (p.weight (w 3) - p.weight (w 1))| ≤ CyclicQuartic.cutoff p.b ∧
      (p.weight (w 2) - p.weight (w 0))^2 + (p.weight (w 3) - p.weight (w 1))^2 ≤ 1/4 ∧
      ((coeff (p.weight ∘ w) 2)^2 ≤ 1/3 ∨ ∀ (x : ℂ) (n : ℕ),
        x ∈ L → σ (w 1) x = -x → x^2 = n → IsSquare (2*n))) :
    False := by
  obtain ⟨t,h⟩ := p.trace_data w base
  obtain ⟨co,adj,faith,cut⟩ := bound
  refine CyclicQuartic.Data.impossible ⟨h,?_,orient,?_,?_,co,adj,faith,?_,
    p.cycle_products w law,?_,p.cycle_difference w law,p.cycle_alternant w law⟩
  · intro i
    simp only [Function.comp_apply,base]
    exact p.weight_min _
  · obtain ⟨n,eq⟩ := p.translate_moment w (c := true) law 1
    refine ⟨n,?_⟩
    rw [← eq,Fin.sum_univ_four]
    norm_num [quarticMul]
    ring
  · obtain ⟨n,eq⟩ := p.translate_moment w (c := true) law 2
    refine ⟨n,?_⟩
    rw [← eq,Fin.sum_univ_four]
    norm_num [quarticMul]
    ring
  · intro ne
    obtain ⟨n,eq,non,mod⟩ := p.coeff_square w (c := true) law h.trace 2 (by decide) (.inr rfl) ne
    refine ⟨n,eq,non,mod,cut.imp_right fun sq => ?_⟩
    exact sq _ _ (p.coeff_mem w 2)
      (p.coeff_flip w (c := true) law 2 1 (by decide) (.inr rfl) (by decide))
      (by exact_mod_cast eq)
  · obtain ⟨n,_,eq,mod⟩ := p.ratio_norm w
    refine ⟨n,?_,mod⟩
    rw [← eq,Fin.prod_univ_four]
    simp only [Function.comp_apply]
    ring

end QuarticDeficit
end CatLib.RankFive
