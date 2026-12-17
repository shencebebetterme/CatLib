/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:49:45 +08:00
-/
module

public import CatLib.Modular.WZW.AdjointSummands
public import CatLib.Modular.WZW.FirstWallSteps
public import CatLib.Modular.WZW.VacuumExtensions

/-! # Testing morphisms from an indecomposable by one vector

Any map out of a finite-length indecomposable that kills a given
nonzero vector vanishes in the trace quotient. Applied to an outer
highest vector in an adjoint product, this rules out every interior
target and every other interior product with the adjoint.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
variable {U V : h.RibbonAmbient}

theorem indecomposable_ambient (d : Indecomposable U.obj.obj) :
    Indecomposable U := by
  let F := h.balancing.ribbonObjects.ι ⋙ h.cactus.good.ι
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have refl (X : h.RibbonAmbient) (z : IsZero (F.obj X)) : IsZero X := by
    rw [IsZero.iff_id_eq_zero]
    apply F.map_injective
    rw [F.map_id,F.map_zero]
    exact z.eq_of_src _ _
  refine ⟨fun z => d.1 (F.map_isZero z),?_⟩
  intro X Y e
  exact (d.2 _ _ (F.mapIso e ≪≫ F.mapBiprod X Y)).imp (refl X) (refl Y)

/-- An endomorphism of an indecomposable with nonzero kernel is nilpotent.
We apply this to every return composite in the trace pairing. -/
theorem projection_zero_of_killed (d : Indecomposable U.obj.obj)
    {u : U.obj.obj.obj.obj.V} (nu : u ≠ 0)
    (f : U ⟶ V) (hf : f.hom.hom.hom.val.hom.hom u = 0) :
    h.ambientProjection.map f = 0 := by
  have := h.ambientTensorCategory
  apply (h.ambientCyclicTrace.map_zero_iff f).mpr
  intro g
  apply h.ambientCyclicTrace.trace_noniso (LocallyFinite.finite_length ℂ U)
    (h.indecomposable_ambient d) (f ≫ g)
  intro iso
  let F := h.balancing.ribbonObjects.ι ⋙ h.cactus.good.ι ⋙ TypeOne.forget (t.quantumDatum k) ⋙
    FiniteModuleRep.forget ℂ (t.restricted k)
  have inj : Function.Injective (F.map (f ≫ g)).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply nu
  apply inj
  rw [map_zero]
  change g.hom.hom.hom.val.hom.hom (f.hom.hom.hom.val.hom.hom u) = 0
  rw [hf,map_zero]

theorem projection_zero_of_no_highest (d : Indecomposable U.obj.obj)
    {x : Fin t.rank → ℕ} {u : U.obj.obj.obj.obj.V}
    (hu : GradedHighest x U.obj.obj.obj u)
    (hn : ∀ v : V.obj.obj.obj.obj.V, ¬ GradedHighest x V.obj.obj.obj v)
    (f : h.ambientProjection.obj U ⟶ h.ambientProjection.obj V) : f = 0 := by
  obtain ⟨g,rfl⟩ := h.ambientProjection.map_surjective f
  apply h.projection_zero_of_killed d hu.ne_zero
  exact Classical.byContradiction fun ne => hn _ (hu.map g.hom.hom.hom ne)

variable (a b c : Weight t k) (ha : t.level a.val = k) (hb : b.val = t.adjointLabel)
    (d : Indecomposable U.obj.obj) {u : U.obj.obj.obj.obj.V}
    (hu : GradedHighest a.adjointSum.val U.obj.obj.obj u)

include ha d hu in
theorem outer_to_interior_zero (nc : h.dimension c ≠ 0)
    (f : h.ambientProjection.obj U ⟶ h.projected c nc) : f = 0 := by
  apply h.projection_zero_of_no_highest d hu _ f
  intro v hv
  have le : t.signedLevel a.adjointSum.degree ≤ (k : ℤ) :=
    c.levelBound.of_proj hv.proj hv.ne_zero
  have eq : t.signedLevel a.adjointSum.degree = (t.level a.adjointSum.val : ℤ) :=
    t.signedLevel_cast _
  rw [eq,a.adjointSum_level ha] at le
  omega

include ha hb d hu in
theorem outer_to_other_product_zero (ne : c ≠ a) (nb : h.dimension b ≠ 0)
    (nc : h.dimension c ≠ 0)
    (f : h.ambientProjection.obj U ⟶ h.projected c nc ⊗ h.projected b nb) : f = 0 := by
  apply h.projection_zero_of_no_highest (V := h.ribbonLine c nc ⊗ h.ribbonLine b nb) d hu _ f
  intro v hv
  have e := c.adjoint_highest_outer b hb a.adjointSum (a.adjointSum_level ha) hv
  have e' : a.adjointSum.degree = a.degree + b.degree := by
    ext i
    simp [Weight.degree,Weight.adjointSum,hb]
  exact ne (Weight.degree_injective (add_right_cancel (e.symm.trans e')))

end CatLib.WZW.DynkinType.LongestAction
