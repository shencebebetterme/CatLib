/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:12:53 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenSector
public import CatLib.Models.SlTwo.RibbonWeights
public import CatLib.Modular.PositiveInvertible
public import CatLib.FusionCategory.BosonAlgebra

/-! # The regular algebra of SU(2) at levels divisible by four

This extends Ce Shen's order-two algebra at level four to every positive
level divisible by four. The twist of the highest weight is trivial, and
the positive ribbon identifies it with the self-braiding scalar.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.Boson
open CategoryTheory MonoidalCategory FusionCenter Transitive Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (N : ℕ)

abbrev J := labels (4*N) (boson N)
abbrev T := 𝟙_ (SU2 (4*N)) ⊞ (J N).rep

theorem dim : fusionFPDim ℂ (J N).rep = 1 :=
  ((data (4*N)).fpDim (boson N)).trans (qdim_boson N)

theorem square : Nonempty ((J N).rep ⊗ (J N).rep ≅ 𝟙_ (SU2 (4*N))) := by
  have inv := tensorInvertible_of_fusionFPDim_sq ℂ (J N) (by rw [dim,one_pow])
  let := (inv.pairing_isIso ((J N).repᘁ : SU2 (4*N))).2
  let t : (fusionDualClass ℂ (J N)).rep ≅ ((J N).repᘁ : SU2 (4*N)) :=
    fusionDualClassRepIso ℂ (J N)
  let u : (J N).rep ≅ ((J N).repᘁ : SU2 (4*N)) :=
    eqToIso (congrArg SimpleClass.rep (label_dual (4*N) (boson N)).symm) ≪≫ t
  exact ⟨whiskerLeftIso (J N).rep u ≪≫ (asIso (η_ (J N).rep ((J N).repᘁ : SU2 (4*N)))).symm⟩

theorem self : (β_ (J N).rep (J N).rep).hom = 𝟙 _ := by
  rw [PositiveRibbon.self_braiding_eq_twist (standard_positive _) (J N) (dim N),
    J,weight_twist,twist_boson,one_smul]

@[instance_reducible] def regular : MonObj (T N) := BosonAlgebra.algebra (square N).some (self N)
attribute [local instance] regular

theorem ne_unit (hn : 0 < N) : ¬ Nonempty ((J N).rep ≅ 𝟙_ (SU2 (4*N))) := by
  rintro ⟨u⟩
  let : Simple (𝟙_ (SU2 (4*N))) := FusionCategory.simpleUnit ℂ
  have h : J N = labels (4*N) 0 := (J N).of_rep.symm.trans (SimpleClass.of_eq_iff.mpr ⟨u⟩)
  exact boson_ne_zero hn ((labels (4*N)).injective h)

theorem etale (hn : 0 < N) : IsConnectedEtaleAlgebraObject ℂ (T N) :=
  BosonAlgebra.connectedEtale (square N).some (self N) (ne_unit N hn)

end CatLib.SlTwo.SU2.Boson
