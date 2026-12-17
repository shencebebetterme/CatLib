/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:48:22 +08:00
-/
module

public import CatLib.Modular.WZW.LongestSupported
public import CatLib.Modular.WZW.AdditiveGenerators
public import CatLib.TensorCategory.Ribbon.SupportedGenerators

/-! # Generator tests for tensor closure in the WZW trace quotient

A product with any alcove line is controlled by the products with a
generating family. For additive generators, it suffices that each highest
summand split off before projection whenever its weight remains in the alcove.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance] projectedTensorCategory
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
  (hw : ∀ a : Weight t k, a.HasAlcoveCharacter) {I : Type*} (g : I → Weight t k)

local instance (priority := high) generatorQuotientAbelian : Abelian h.AmbientQuotient :=
  h.projectedTensorCategory.abelian

/-- Every projected simple is a summand of a tensor word in the indicated lines. -/
def Generates : Prop := ∀ a, ∃ w : List I, Nonempty (Retract (h.projectedAlcove hw a)
  (generatorWord (h.projectedAlcove hw ∘ g) w))

/-- Only the products whose first factor is a generator need to be examined. -/
def GeneratorSteps : Prop :=
  ∀ i a, simpleSupport (h.support hw) (h.projectedAlcove hw (g i) ⊗ h.projectedAlcove hw a)

theorem tensorClosed_of_generators (generate : h.Generates hw g) (step : h.GeneratorSteps hw g) :
    h.TensorClosed hw :=
  simpleSupport.tensor_of_generators (h.projectedAlcoveClasses hw) (h.projectedAlcove hw)
    (h.projectedRepIso hw) h.projected_semisimple (h.projectedAlcove hw ∘ g) step generate

theorem tensorClosed_iff_generatorSteps (generate : h.Generates hw g) :
    h.TensorClosed hw ↔ h.GeneratorSteps hw g :=
  ⟨fun closed i => closed (g i), h.tensorClosed_of_generators hw g generate⟩

/-- A summand in the type-one category restricts through both full subcategories,
then projects to a summand of the same product in the quotient. -/
def projectedRetract {a b c : Weight t k}
    (r : Retract c.integrableModule (a.integrableModule ⊗ b.integrableModule)) :
    Retract (h.projectedAlcove hw c) (h.projectedAlcove hw a ⊗ h.projectedAlcove hw b) := by
  let F := h.balancing.ribbonObjects.ι ⋙ h.cactus.good.ι
  let X := h.ribbonAlcove hw c
  let Y := h.ribbonAlcove hw a ⊗ h.ribbonAlcove hw b
  let e : Retract (F.obj X) (F.obj Y) := r
  let d : Retract X Y := ⟨F.preimage e.i, F.preimage e.r, by
    apply F.map_injective
    rw [F.map_comp, F.map_preimage, F.map_preimage, e.retract, F.map_id]⟩
  exact d.map h.ambientProjection

theorem generates_of_additive (hg : Weight.AdditiveGenerators g)
    (split : ∀ a b c : Weight t k, a.val + b.val = c.val →
      Nonempty (Retract c.integrableModule (a.integrableModule ⊗ b.integrableModule))) :
    h.Generates hw g := by
  intro a
  refine hg.induction (P := fun x => ∃ w, Nonempty (Retract (h.projectedAlcove hw x)
    (generatorWord (h.projectedAlcove hw ∘ g) w))) ?_ ?_ a
  · exact ⟨[], ⟨Retract.ofIso (h.projectedVacuumIso hw)⟩⟩
  · rintro i x y eq ⟨w,⟨r⟩⟩
    obtain ⟨d⟩ := split x (g i) y ((add_comm _ _).trans eq)
    refine ⟨w ++ [i], ?_⟩
    unfold generatorWord
    rw [List.foldl_append]
    exact ⟨(h.projectedRetract hw d).trans (r.map (tensorRight (h.projectedAlcove hw (g i))))⟩

end CatLib.WZW.DynkinType.LongestAction
