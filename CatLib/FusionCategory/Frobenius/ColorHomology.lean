/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:31:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColorSpectrum
public import CatLib.FusionCategory.Frobenius.BarComparison

/-! # Simultaneous color decompositions on homology

A spanning family of homogeneous chains gives homogeneous representatives
for all classes. This uses only the equivariance of the two differentials
around the degree under consideration.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid.Dilation
open CategoryTheory Hochschild.Bar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I : Type*} {S : ShortComplex (ModuleCat ℂ)} (u : I → (S ⟶ S))

theorem class_mem {c : I → ℕ} {x : S.X₂} (hx : S.g x = 0)
    (hc : x ∈ space (fun i => (u i).τ₂.hom) c) :
    cycleClass S x hx ∈ space (fun i => (ShortComplex.homologyMap (u i)).hom) c := by
  intro i
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  change S.homologyι (ShortComplex.homologyMap (u i) (S.homologyπ _)) =
    S.homologyι.hom ((2 : ℂ) ^ c i • cycleClass S x hx)
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ShortComplex.π_homologyMap_ι,
    ModuleCat.comp_apply, ← ModuleCat.comp_apply S.moduleCatCyclesIso.inv S.iCycles,
    ShortComplex.moduleCatCyclesIso_inv_iCycles, map_smul]
  change S.pOpcycles ((u i).τ₂ x) = (2 : ℂ) ^ c i • S.homologyι (cycleClass S x hx)
  rw [cycleClass_ι, show (u i).τ₂ x = (2 : ℂ) ^ c i • x from hc i]
  exact map_smul S.pOpcycles.hom _ _

theorem spans_homology (h : Spans (fun i => (u i).τ₂.hom)) :
    Spans (fun i => (ShortComplex.homologyMap (u i)).hom) := by
  refine top_unique ?_
  intro z _
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance z
  let T := fun i => (u i).τ₂.hom
  let x := S.iCycles y
  have hx : S.g x = 0 := by
    unfold x
    rw [← ModuleCat.comp_apply, S.iCycles_g]
    rfl
  have hz (c) : S.g (project T h c x) = 0 := by
    refine project_ker T (fun i => (u i).τ₃.hom) h S.g.hom ?_ hx c
    intro i v
    change S.g ((u i).τ₂ v) = (u i).τ₃ (S.g v)
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, (u i).comm₂₃]
  obtain ⟨s,hs⟩ := sum_project T h x
  let f := fun c => cycleClass S (project T h c x) (hz c)
  have e : ∑ c ∈ s, f c = S.homologyπ y := by
    apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
    change S.homologyι.hom (∑ c ∈ s, f c) = S.homologyι (S.homologyπ y)
    rw [map_sum, ← ModuleCat.comp_apply, ShortComplex.homology_π_ι, ModuleCat.comp_apply]
    change ∑ c ∈ s, S.homologyι (cycleClass S _ _) = S.pOpcycles x
    simp_rw [cycleClass_ι]
    exact (map_sum S.pOpcycles.hom (fun c => project T h c x) s).symm.trans
      (congrArg S.pOpcycles hs)
  rw [← e]
  exact Submodule.sum_mem _ fun c _ => (le_iSup _ c : space _ c ≤ _) <|
    class_mem u (hz c) (project_mem T h c x)

theorem spans_chain_homology {K : ChainComplex (ModuleCat ℂ) ℕ}
    (t : I → (K ⟶ K)) (n : ℕ) (h : Spans (fun i => ((t i).f n).hom)) :
    Spans (fun i => (HomologicalComplex.homologyMap (t i) n).hom) :=
  spans_homology (S := K.sc n)
    (fun i => (HomologicalComplex.shortComplexFunctor _ _ n).map (t i)) h

end CatLib.Frobenius.ColoredBraid.Dilation
