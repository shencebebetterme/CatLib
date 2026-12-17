/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:54:14 +08:00
-/
module

public import CatLib.Modular.WZW.AdjointProjection
public import CatLib.Modular.WZW.AdjointBalancing
public import CatLib.Modular.WZW.AdjointPhase
public import CatLib.Modular.WZW.ProductSteps

/-! # A resolution of the adjoint product at the last interior level

The highest tensor gives one distinguished projected summand. Its twist
agrees with that of the starting line. Every other summand projects to an
interior line or zero if the wall summands in this product have zero trace.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig DynkinType
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (hk : 1 ≤ k) (a b : Weight t k)

namespace Weight
local notation "z" => a.alcoveVector ⊗ₜ[ℂ] b.alcoveVector

theorem adjoint_other_closed (hb : b.val = t.adjointLabel)
    {n : ℕ} (W : Fin n → t.TypeOneModules k) (d : ∀ j, Indecomposable (W j))
    (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ W) (i : Fin n)
    (hi : (e.hom ≫ biproduct.π W i).hom.val.hom.hom (z) ≠ 0) (j : Fin n) (hj : j ≠ i) :
    ∃ c : Weight t (k+1), Nonempty (W j ≅ c.closedModule hk) := by
  have h : BoundedAbove (W j) (k+1) := by
    by_contra h
    obtain ⟨u,hu⟩ := a.adjoint_outer_mono b hb (biproduct.ι W j ≫ e.inv) h
    apply hi
    rw [← hu]
    have eq : (biproduct.ι W j ≫ e.inv) ≫ (e.hom ≫ biproduct.π W i) = 0 := by
      simp [biproduct.ι_π_ne W hj]
    exact congrArg (fun f : W j ⟶ W i => f.hom.val.hom.hom u) eq
  have : FiniteDimensional ℂ (End (W j)) := End.linearEquiv.symm.finiteDimensional
  have : Simple (W j) :=
    (image_simple_or_zero ℂ (𝟭 _) (d j) (h.semisimple_closed hk)).resolve_right (d j).1
  exact h.simple_closed hk

/-- Only the wall summands of this product need vanish. -/
def WallSummandsVanish : Prop :=
  ∀ c : Weight t (k+1), t.level c.val = k+1 →
    Nonempty (Retract (c.closedModule hk) (a.integrableModule ⊗ b.integrableModule)) →
    t.probeValue k (c.closedModule hk) 0 = 0

end Weight

namespace DynkinType.LongestAction
variable (h : t.LongestAction k)
attribute [local instance] projectedTensorCategory
local instance (priority := high) adjointQuotientAbelian : Abelian h.AmbientQuotient :=
  h.projectedTensorCategory.abelian

local notation "P" => h.ambientProjection
local notation "Q" => h.projectedRibbon
local notation "z" => a.alcoveVector ⊗ₜ[ℂ] b.alcoveVector

theorem projected_outer_twist (ha : t.level a.val = k) (hb : b.val = t.adjointLabel)
    {U : h.RibbonAmbient} (d : Indecomposable U.obj.obj)
    (p : h.line a ⊗ h.line b ⟶ U.obj) (hp : p.hom.hom.val.hom.hom (z) ≠ 0) :
    (Q).θ.hom.app ((P).obj U) = a.twist • 𝟙 ((P).obj U) := by
  have e := h.balancing_projected_top a b p
  rw [a.adjointPhase b ha hb] at e
  have v : (P).map ((show U ⟶ U from h.ambientRibbon.θ.hom.app U) - a.twist • 𝟙 U) = 0 := by
    apply h.projection_zero_of_killed d hp
    exact sub_eq_zero.mpr e
  rw [Functor.map_sub,Functor.map_smul,h.ambientProjection.map_id,sub_eq_zero] at v
  exact v

theorem projected_closed_iso {U : h.RibbonAmbient} (c : Weight t (k+1))
    (e : U.obj.obj ≅ c.closedModule hk)
    (hz : t.level c.val = k+1 → t.probeValue k (c.closedModule hk) 0 = 0) :
    IsZero ((P).obj U) ∨
      ∃ x : Weight t k, Nonempty ((P).obj U ≅ h.projected x (h.dimension_nonzero x)) := by
  have hg : h.cactus.good (c.closedModule hk) :=
    h.cactus.good.prop_of_mono e.inv U.obj.property
  let e' : U.obj ≅ (⟨c.closedModule hk,hg⟩ : h.Modules) := h.cactus.good.isoMk e
  have hr : h.balancing.ribbonObjects (⟨c.closedModule hk,hg⟩ : h.Modules) :=
    h.balancing.ribbonObjects.prop_of_mono e'.inv U.property
  let V : h.RibbonAmbient := ⟨⟨c.closedModule hk,hg⟩,hr⟩
  let f : (P).obj U ≅ (P).obj V := (P).mapIso (h.balancing.ribbonObjects.isoMk e')
  by_cases hc : t.level c.val ≤ k
  · exact Or.inr ⟨⟨c.val,hc⟩,⟨f⟩⟩
  have := c.property
  have : Simple V.obj.obj := c.simple_closed hk
  exact Or.inl ((h.projected_zero_of_probe V (hz (by omega))).of_iso f)

theorem projected_zero_iff_probe (U : h.RibbonAmbient) (d : Indecomposable U.obj.obj) :
    IsZero ((P).obj U) ↔ t.probeValue k U.obj.obj 0 = 0 := by
  have := h.ambientTensorCategory
  rw [h.ambientCyclicTrace.isZero_project_iff (h.indecomposable_ambient d)]
  change (h.ambientRibbon.trace (𝟙 U)).asHom = 0 ↔ _
  rw [← zero_smul ℂ (𝟙 (𝟙_ h.RibbonAmbient)), h.ambientTrace_eq_smul_iff, h.trace,probeValue_zero]
  change _ ↔ ((t.typeOnePivotal k).leftTrace (𝟙 U.obj.obj)).hom.val.hom.hom (1 : ℂ) = 0
  rw [typeOneTrace]
  rfl

end DynkinType.LongestAction
end CatLib.WZW
