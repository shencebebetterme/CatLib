/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:40:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Monoidal
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Coreflexive

/-! # Interchanging a cotensor product and an equalizer -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced LaxCentralCoalgebra
variable [ComonObj H]

namespace Cotensor
variable (S : Cotensor H)

variable {M N P Q X Y : Comodule H}

/-- An equalizer on underlying tensor products descends through the
cotensor inclusions when the map on the balancing objects is monic. -/
def interchange (e : M ⟶ P) (d : N ⟶ Q) (f g : P ⟶ X) (h k : Q ⟶ Y)
    (w : (e.f ⊗ₘ d.f) ≫ (f.f ⊗ₘ h.f) = (e.f ⊗ₘ d.f) ≫ (g.f ⊗ₘ k.f))
    (L : IsLimit (Fork.ofι _ w)) [Mono (e.f ⊗ₘ H ◁ d.f)]
    (v : (S.map e d).f ≫ (S.map f h).f = (S.map e d).f ≫ (S.map g k).f) :
    IsLimit (Fork.ofι _ v) := by
  have : Mono (e.f ⊗ₘ d.f) := mono_of_isLimit_fork L
  refine Fork.IsLimit.mk' _ fun t => ?_
  have tw : (t.ι ≫ S.i P Q) ≫ (f.f ⊗ₘ h.f) = (t.ι ≫ S.i P Q) ≫ (g.f ⊗ₘ k.f) := by
    rw [assoc,assoc,← S.map_i,← S.map_i,← assoc,← assoc,t.condition]
  obtain ⟨u,hu⟩ := Fork.IsLimit.lift' L _ tw
  change u ≫ (e.f ⊗ₘ d.f) = t.ι ≫ S.i P Q at hu
  have b : u ≫ S.r.first M N = u ≫ second M N := by
    rw [← cancel_mono (e.f ⊗ₘ H ◁ d.f),assoc,assoc,← S.first_nat,← second_nat,
      ← assoc,← assoc,hu,assoc,assoc]
    exact congrArg (t.ι ≫ ·) (S.p P Q).condition
  let z := (S.p M N).lift u b
  have a : z ≫ (S.map e d).f = t.ι := by
    rw [← cancel_mono (S.i P Q),assoc,S.map_i,← assoc]
    exact (congrArg (· ≫ (e.f ⊗ₘ d.f)) ((S.p M N).fac u b)).trans hu
  refine ⟨z,a,?_⟩
  intro m hm
  change m ≫ (S.map e d).f = t.ι at hm
  rw [← cancel_mono (S.i M N),← cancel_mono (e.f ⊗ₘ d.f),assoc,assoc,← S.map_i,
    ← assoc,← assoc,hm,a]

end Cotensor
end CatLib.Bimonad
