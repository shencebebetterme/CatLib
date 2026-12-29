/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:20:10 +08:00
-/
module

public import CatLib.TemperleyLieb.TiltingComparison

/-! # Unit comparisons for juxtaposition

The Jones–Wenzl projector on zero strands is the tensor unit. Its image
is the vacuum line in SU(2) and the trivial module in the tilting quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.TemperleyLieb
open CategoryTheory MonoidalCategory SlTwo QuantumSL2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable (ℓ : ℕ)
local notation "δ" => loopValue ℓ
local notation "C" => CategoryTheory.Quotient (karoubiNegligibleRel ℂ δ)
local notation "Q" => Quotient.functor (karoubiNegligibleRel ℂ δ)
local notation "P" a:max => jwKaroubi ℂ δ a

def vacuum : (jwGenerators ℓ).obj 0 ≅ 𝟙_ (C) := by
  change (Q).obj (P 0) ≅ _
  rw [jwKaroubi_zero]
  exact Iso.refl _

def su2UnitIso : 𝟙_ (SU2 ℓ) ≅ (toSU2 ℓ).obj (𝟙_ (C)) :=
  (lineIso ℓ 0).symm ≪≫ (toSU2 ℓ).mapIso (vacuum ℓ)

variable {ℓ}
variable {q : ℂˣ} (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2))
    [TensorStable (Tilting.qtrace q).relation]

def tiltingUnitIso :
    𝟙_ (Tilting.Quotient q) ≅ (tiltingFunctor h).obj (𝟙_ (C)) :=
  ((Tilting.project q).mapIso (Weyl.zeroIso h)).symm ≪≫
    (tiltingIso h 0).symm ≪≫ (tiltingFunctor h).mapIso (vacuum ℓ)

end CatLib.TemperleyLieb
