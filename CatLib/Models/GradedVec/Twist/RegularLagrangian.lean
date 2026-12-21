/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:09:57 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.EtaleRegularFunctions
public import CatLib.Models.GradedVec.Twist.EtaleFullCenter
public import CatLib.FusionCategory.Pointed.ConjugateAlgebra

/-! # Uniqueness of the regular Lagrangian algebra by unit multiplicity -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec FusionCenter
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜]
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → 𝕜ˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (T U : Mon (Center (TwistedGradedVec ω h)))
local notation "V" => TwistedGradedVec ω h

include n in
theorem fullSupport_bot_of_unitMultiplicity (lag : IsLagrangianAlgebra 𝕜 T.X)
    (ge : Fintype.card G ≤ Module.finrank 𝕜 (T.X.1 ⟶ 𝟙_ V)) :
    ∃ (γ : (⊥ : Subgroup G) → (⊥ : Subgroup G) → 𝕜ˣ)
      (hγ : IsSubgroupAlgebraCochain ω ⊥ γ), Nonempty (T ≅ hγ.fullSupport.algebra h n) := by
  obtain ⟨H,γ,hγ,⟨e⟩⟩ := (lagrangian_iff_fullSupport h n T).mp lag
  let i := (Center.forget V).mapIso ((Mon.forget _).mapIso e)
  have eq : Module.finrank 𝕜 (T.X.1 ⟶ 𝟙_ V) = H.index :=
    (Linear.homCongr 𝕜 i (Iso.refl _)).finrank_eq.trans (hγ.fullSupport.unitMultiplicity h n)
  rw [eq,← Nat.card_eq_fintype_card,← H.index_mul_card] at ge
  have bot : H = ⊥ := by
    apply Subgroup.card_eq_one.mp
    exact le_antisymm (Nat.le_of_mul_le_mul_left (ge.trans_eq (mul_one H.index).symm)
      (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)) Nat.card_pos
  subst H
  exact ⟨γ,hγ,⟨e⟩⟩

include n in
theorem regularLagrangian_unique (lt : IsLagrangianAlgebra 𝕜 T.X)
    (lu : IsLagrangianAlgebra 𝕜 U.X)
    (mt : Fintype.card G ≤ Module.finrank 𝕜 (T.X.1 ⟶ 𝟙_ V))
    (mu : Fintype.card G ≤ Module.finrank 𝕜 (U.X.1 ⟶ 𝟙_ V)) :
    Nonempty (T ≅ U) := by
  obtain ⟨γ,hγ,⟨e⟩⟩ := fullSupport_bot_of_unitMultiplicity h n T lt mt
  obtain ⟨ψ,hψ,⟨f⟩⟩ := fullSupport_bot_of_unitMultiplicity h n U lu mu
  suffices w : Nonempty (hγ.fullSupport.algebra h n ≅ hψ.fullSupport.algebra h n) from
    w.map fun i => e ≪≫ i ≪≫ f.symm
  apply TwistedEtaleDatum.fullSupport_iso_of_morita h n hγ hψ
  apply (algebraMoritaEquivalent_iff _ _).mpr
  have eq : ∀ a : (⊥ : Subgroup G), a = 1 := fun a => Subtype.ext (Subgroup.mem_bot.mp a.property)
  let s := fun _ : (⊥ : Subgroup G) => γ 1 1 / ψ 1 1
  have hs : ∀ a b, γ a b * s (a*b) = s a * s b * ψ a b := by
    intro a b
    rw [eq a,eq b]
    unfold s
    rw [mul_assoc,div_mul_cancel,mul_comm]
  obtain ⟨i⟩ := (SubgroupAlgebra.iso_iff_rescaling ⊥ (Set.toFinite _) h γ ψ hγ hψ).mpr ⟨s,hs⟩
  exact ⟨TwoCategory.rightModulesEquivalence i⟩

end CatLib.TwistedGradedVec
