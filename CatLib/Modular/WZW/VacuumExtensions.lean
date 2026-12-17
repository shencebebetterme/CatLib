/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:00:46 +08:00
-/
module

public import CatLib.Modular.WZW.VacuumOrbit
public import CatLib.Modular.WZW.BoundedAbove
public import CatLib.Modular.WZW.ProbeSeparation
public import CatLib.Modular.WZW.MaximalLoop
public import CatLib.Modular.WZW.AlcoveSelfExtension
public import CatLib.TensorCategory.Pivotal.IsolatedUnit

/-! # Isolation of the tensor unit through twice the alcove level

An extension by a simple module either has distinct scalar actions of a
central loop on its ends, or the simple belongs to the vacuum orbit.
In the latter case the level bound forces it to be the vacuum itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory CategoryTheory.Abelian MonoidalCategory QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe w
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
local notation "V" => Weight.vacuum t k

theorem loop_vacuum (Y : t.TypeOneModules k) :
    (h.loop Y).app (V).integrableModule = t.probeValue k Y 0 • 𝟙 (V).integrableModule := by
  let := Y.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ Y.obj.obj.V)
  rw [t.probeValue_eq]
  exact h.loop_scalar (V) Y

private theorem vacuum_or_probe_ne (a : Weight t (2*k)) :
    a.val = 0 ∨ ∃ Y : t.TypeOneModules k, t.probeValue k Y 0 ≠ t.probeValue k Y a.val := by
  by_cases hk : 1 ≤ k
  · by_cases he : ∀ Y : t.TypeOneModules k, t.probeValue k Y a.val = t.probeValue k Y 0
    · obtain ⟨u,hu⟩ := t.affineRelated_of_probe k hk a.val 0 he
      exact Or.inl (t.affineRelated_vacuum k u hu a.property)
    · obtain ⟨Y,hY⟩ := not_forall.mp he
      exact Or.inr ⟨Y,Ne.symm hY⟩
  left
  funext i
  have hi := (t.coord_le_level a.val i).trans a.property
  change a.val i = 0
  omega

variable (t k) in
def vacuumUnitIso : (V).integrableModule ≅ 𝟙_ (t.TypeOneModules k) := by
  let : Simple (WeightModule.unit (t.quantumDatum k)) :=
    RingCategory.simpleUnit (C := t.WeightModules k) ℂ
  exact (typeOne _).isoMk ((V).simpleIso (V).realizable (t.vacuum_highest k))

include h in
theorem vacuum_ext [HasExt.{w} (t.TypeOneModules k)] (S : t.TypeOneModules k) [Simple S] (hs : BoundedAbove S (2*k)) :
    Subsingleton (Ext.{w} (𝟙_ (t.TypeOneModules k)) S 1) := by
  apply subsingleton_ext_of_iso (vacuumUnitIso t k).symm (Iso.refl S)
  obtain ⟨a,x,hx,hm⟩ := hs.highest
  rcases vacuum_or_probe_ne a with ha | ⟨Y,hY⟩
  · have hv : GradedHighest (V).val S.obj x := by
      rw [ha] at hx
      exact hx
    let : Simple S.obj := simple_underlying S
    let e : S ≅ (V).integrableModule := (typeOne _).isoMk ((V).simpleIso (V).realizable hv).symm
    apply subsingleton_ext_of_iso (Iso.refl _) e
    apply subsingleton_ext_one_of_split
    intro U i p z ex
    exact (V).selfExtension_split ex
  · apply subsingleton_ext_one_of_split
    intro U i p z ex
    exact splitEpi_of_distinct_scalars ex (h.loop Y) (h.loop_vacuum Y)
      (h.loop_top Y a.val (X := S) hx.proj hx.ne_zero hm) hY

include h in
theorem leftTrace_ne_zero (a : Weight t k) :
    (t.typeOnePivotal k).leftTrace (𝟙 a.integrableModule) ≠ 0 := by
  let := HasExt.standard (t.TypeOneModules k)
  have ha := BoundedAbove.of_levelBound a.levelBound
  have hs : BoundedAbove (a.integrableModule ⊗ (a.integrableModuleᘁ : t.TypeOneModules k)) (2*k) :=
    (two_mul k).symm ▸ ha.tensor ha.dual
  have hv := leftQuantumTrace_ne_zero_of_isolated_unit ℂ (X := a.integrableModule)
    ((t.typeOnePivotal k).iso.app a.integrableModule)
    (fun S _ ⟨_,i,p,_,_⟩ => h.vacuum_ext S ((hs.of_mono i).of_epi p))
  intro he
  apply hv
  apply End.ext
  rw [PivotalStructure.leftTrace_id] at he
  exact he

/-- Every alcove simple has nonzero pivotal dimension. Isolation of the
unit suffices, without knowing the character of the simple. -/
theorem dimension_nonzero (a : Weight t k) : h.dimension a ≠ 0 := by
  intro he
  have e := (h.unit_eq_smul_iff (h.pivotal.leftTrace (𝟙 (h.line a))) 0).mpr he
  rw [zero_smul] at e
  apply h.leftTrace_ne_zero a
  apply (typeOne (t.quantumDatum k)).ι.map_injective
  rw [Functor.map_zero]
  change ((t.typeOnePivotal k).leftTrace (𝟙 a.integrableModule)).hom = 0
  rw [t.typeOneTrace]
  have f := h.trace (𝟙 (h.line a))
  rw [e] at f
  exact f.symm

end CatLib.WZW.DynkinType.LongestAction
