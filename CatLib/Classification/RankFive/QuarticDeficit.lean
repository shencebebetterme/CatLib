/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:51:24 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticBounds
public import CatLib.Classification.RankFive.QuarticTrace.Exclusion

/-!
# Quartic descent for complex fusion categories of rank five

The complementary rational character determines the integral order.
After numbering the conjugates, the conductor bounds for the signed row
give precisely the two alternatives of §6.3 in S. Palcoux, *Grothendieck
rings of complex fusion categories, rank 5*, hexagon:2611.00986v3.
Neither alternative admits a strict deficit.
-/

@[expose] public section
namespace CatLib.RankFive
open CategoryTheory IntrinsicSphericalization BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts dimensionField_finite
  dimensionField_isAbelianGalois
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable [Fintype (SimpleClass (Cover C))]
variable [Fintype (signedGrothendieckRing C →+* ℂ)]
variable {γ : ℂ ≃ₐ[ℚ] ℂ}

/-- In degree four the maximal conjugate attains the Perron dimension. -/
theorem SignedDeficit.no_quartic (h : SignedDeficit C γ)
    (deg : Module.finrank ℚ (dimensionField C) = 4) : False := by
  obtain ⟨p⟩ := h.quartic deg
  let := Fintype.ofFinite (dimensionField C ≃ₐ[ℚ] dimensionField C)
  have size : Nat.card (dimensionField C ≃ₐ[ℚ] dimensionField C) = 4 :=
    Nat.card_eq_fintype_card.trans ((dimensionField_card C).trans deg)
  obtain ⟨w,base,order⟩ := QuarticTrace.enumeration size p.weight p.ratio
    p.weight_min p.ratio_injective
  rcases order with ⟨law,klein,le,tie⟩|⟨law,powers,orient⟩
  · exact p.no_klein w base law le tie
      (p.toSignedDeficit.klein_bounds w base (p.weight ∘ w) (fun _ => rfl) klein)
  · exact p.no_cycle w base law orient
      (p.toSignedDeficit.cycle_bounds deg p.ψ p.out p.b p.signed w base (p.weight ∘ w)
        (fun _ => rfl) powers)

end CatLib.RankFive
