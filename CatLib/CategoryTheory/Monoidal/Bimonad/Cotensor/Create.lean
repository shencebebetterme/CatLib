/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:22:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Coactions

/-! # Creating the coaction on a cotensor product -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced

namespace LaxCentralCoalgebra
variable [ComonObj H] (r : LaxCentralCoalgebra H)

variable (h : Δ[H] ≫ r.s H = Δ[H]) (M N : Comodule H)
variable {W : C} (i : W ⟶ M.A ⊗ N.A)
  (w : i ≫ r.first M N = i ≫ second M N) (p : IsLimit (Fork.ofι i w))

include h w in
theorem lift_condition :
    (i ≫ outer M N.A) ≫ H ◁ r.first M N = (i ≫ outer M N.A) ≫ H ◁ second M N := by
  rw [assoc,assoc,r.outer_first h,outer_second,← assoc,w,assoc]

variable [PreservesLimit (parallelPair (r.first M N) (second M N)) (tensorLeft H)]

def action : W ⟶ H ⊗ W :=
  (isLimitForkMapOfIsLimit (tensorLeft H) w p).lift (Fork.ofι _ (r.lift_condition h M N i w))

@[reassoc] theorem action_fac :
    r.action h M N i w p ≫ H ◁ i = i ≫ outer M N.A :=
  (isLimitForkMapOfIsLimit (tensorLeft H) w p).fac
    (Fork.ofι _ (r.lift_condition h M N i w)) WalkingParallelPair.zero

omit [PreservesLimit (parallelPair (r.first M N) (second M N)) (tensorLeft H)] in
include p in
theorem double_mono
    [PreservesLimit (parallelPair (r.first M N) (second M N)) (tensorLeft H ⋙ tensorLeft H)] :
    Mono (H ◁ H ◁ i) :=
  mono_of_isLimit_fork (isLimitForkMapOfIsLimit (tensorLeft H ⋙ tensorLeft H) w p)

/-- Create the coaction when the equalizer is preserved after one and two applications
of H ⊗ −. For the second application, just monicity of the mapped inclusion suffices. -/
def create [Mono (H ◁ H ◁ i)] : r.Product M N where
  obj := {
    A := W
    a := r.action h M N i w p
    counit := by
      have : Mono i := mono_of_isLimit_fork p
      change r.action h M N i w p ≫ ε[H] ▷ W ≫ (λ_ W).hom = 𝟙 W
      rw [← cancel_mono i,assoc,assoc,← leftUnitor_naturality,← whisker_exchange_assoc,
        r.action_fac_assoc,outer_counit,id_comp,comp_id]
    coassoc := by
      let a := r.action h M N i w p
      change a ≫ Δ[H] ▷ W ≫ (α_ H H W).hom = a ≫ H ◁ a
      have t : a ≫ H ◁ i = i ≫ outer M N.A := r.action_fac h M N i w p
      rw [← cancel_mono (H ◁ H ◁ i),assoc,assoc,← associator_naturality_right,
        ← whisker_exchange_assoc,← assoc,t,assoc,← outer_assoc,
        assoc a,← whiskerLeft_comp,t,whiskerLeft_comp,← assoc a,t,assoc] }
  incl := i
  condition := w
  limit := p
  coaction := r.action_fac h M N i w p

def product (c : r.Cotensorable) [(tensorLeft H).PreservesMonomorphisms] :
    r.Product M N := by
  obtain ⟨l,t⟩ := c M N
  let j := equalizer.ι (r.first M N) (second M N)
  have : Mono (H ◁ H ◁ j) :=
    inferInstanceAs (Mono ((tensorLeft H).map ((tensorLeft H).map j)))
  exact r.create h M N j (equalizer.condition _ _) (equalizerIsEqualizer _ _)

end LaxCentralCoalgebra
end CatLib.Bimonad
