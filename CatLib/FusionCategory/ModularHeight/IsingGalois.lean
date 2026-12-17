/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:18:59 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingPairReverse
public import CatLib.FusionCategory.Witt.Galois
public import CatLib.FusionCategory.Witt.HalfDimension
public import CatLib.TensorCategory.Module.CanonicalAlgebraCoordinates

/-! # Restoring positivity on a conjugated Ising category

Scalar conjugation fixes multiplicities and Frobenius–Perron dimensions.
When it negates the spin dimension, injectivity of the trace on a simple
object shows that restoring positivity negates precisely its twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter Witt
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

section
variable (X : Witt.Model ℂ) (σ : ℂ ≃+* ℂ)

/-- The old basis, now semilinearly transported, computes the same rank. -/
theorem conjugate_hom (V W : X.C) :
    Module.finrank ℂ ((show (X.conjugate σ).C from V) ⟶ W) = Module.finrank ℂ (V ⟶ W) := by
  let b := conjugateBasis (V := V ⟶ W) σ
  exact (@Module.finrank_eq_card_basis _ _ _ _ (Module.compHom _ σ.symm.toRingHom) _ _ _ b).trans
    (Fintype.card_fin _)

/-- Frobenius–Perron dimension is unchanged on every object. -/
theorem conjugate_fpDim (V : X.C) :
    fusionFPDim ℂ (show (X.conjugate σ).C from V) = fusionFPDim ℂ V := by
  let M := fusionMatrix (C := X.C) ℂ
  have eq : fusionMatrix ℂ (show (X.conjugate σ).C from V) = M V := by
    ext i j
    exact conjugate_fusionMultiplicity σ V j.rep i.rep
  unfold fusionFPDim
  rw [eq]

theorem conjugate_twist (V : X.C) (r : RibbonStructure X.C) {z : ℂ}
    (h : r.θ.hom.app V = z • 𝟙 V) :
    let s : RibbonStructure (X.conjugate σ).C := r
    s.θ.hom.app V = σ z • 𝟙 (show (X.conjugate σ).C from V) := by
  change r.θ.hom.app V = σ.symm (σ z) • 𝟙 V
  rw [σ.symm_apply_apply,h]

end

variable {X : Witt.Model ℂ} {b : ℂ}

private theorem twist_neg {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {s t : RibbonStructure C} (V : C) [Simple V]
    (h : ribbonTrace ℂ s V (𝟙 V) = -ribbonTrace ℂ t V (𝟙 V)) :
    s.θ.hom.app V = -t.θ.hom.app V := by
  apply (cancel_mono (drinfeldIso V).hom).mp
  apply CanonicalAlgebra.trace_injective ℂ (drinfeldIso V)
  rw [Preadditive.neg_comp, map_neg]
  rw [ribbonTrace_id_eq_pivotalDimension,ribbonTrace_id_eq_pivotalDimension] at h
  exact h

/-- Recover the positive ribbon on the Galois conjugate and its spin twist. -/
theorem IsingFactor.positive_conjugate (F : IsingFactor X b)
    (sq : fusionFPDim ℂ F.s ^ 2 = 2)
    (σ : ℂ ≃+* ℂ) (neg : σ (Real.sqrt 2 : ℂ) = -(Real.sqrt 2 : ℂ)) :
    ∃ t : RibbonStructure (X.conjugate σ).C,
      PositiveRibbon t ∧ t.θ.hom.app F.s = (-σ b) • 𝟙 (show (X.conjugate σ).C from F.s) := by
  let := F.simple
  let V : (X.conjugate σ).C := F.s
  let r : RibbonStructure (X.conjugate σ).C := F.r
  have pu : IsPseudoUnitary (X.conjugate σ).C := by
    refine ⟨fun i => drinfeldIso i.rep, ?_⟩
    refine (conjugate_categoricalDim (C := X.C) σ (fun i => drinfeldIso i.rep)).trans ?_
    rw [F.positive.categorical_eq_global, F.dim, conjugate_globalFPDim (C := X.C) σ, F.dim]
    simp only [Complex.ofReal_ofNat,map_ofNat]
  obtain ⟨t,ht⟩ := pseudoUnitary_iff_positiveRibbon.mp pu
  have dim : fusionFPDim ℂ F.s = Real.sqrt 2 := by
    rw [← sq,Real.sqrt_sq (fusionFPDim_pos_of_nonzero ℂ _ (Simple.not_isZero F.s)).le]
  have d : ribbonTrace ℂ r V (𝟙 V) = σ (ribbonTrace ℂ F.r F.s (𝟙 F.s)) :=
    conjugate_unit_scalar (C := X.C) σ (F.r.trace (𝟙 F.s))
  have h : ribbonTrace ℂ t V (𝟙 V) = -ribbonTrace ℂ r V (𝟙 V) := by
    rw [d,F.positive.dimension_eq_fpDim,ht.dimension_eq_fpDim,conjugate_fpDim,
      dim,neg,neg_neg]
  exact ⟨t,ht,(twist_neg V h).trans (by rw [show r.θ.hom.app V = _ from
    conjugate_twist X σ F.s F.r F.spin, neg_smul])⟩

/-- The Galois conjugate, with positivity restored locally on spin. -/
def IsingFactor.conjugate (F : IsingFactor X b)
    (sq : fusionFPDim ℂ F.s ^ 2 = 2)
    (σ : ℂ ≃+* ℂ) (neg : σ (Real.sqrt 2 : ℂ) = -(Real.sqrt 2 : ℂ)) :
    IsingFactor (X.conjugate σ) (-σ b) where
  r := (F.positive_conjugate sq σ neg).choose
  positive := (F.positive_conjugate sq σ neg).choose_spec.1
  dim := (conjugate_globalFPDim (C := X.C) σ).trans F.dim
  f := F.f
  s := F.s
  fermion := F.fermion
  simple := F.simple
  fixed := F.fixed
  spin := (F.positive_conjugate sq σ neg).choose_spec.2

theorem conjugate_etale (σ : ℂ ≃+* ℂ) (K : X.C) [MonObj K]
    (hK : IsConnectedEtaleAlgebraObject ℂ K) :
    IsConnectedEtaleAlgebraObject ℂ (show (X.conjugate σ).C from K) :=
  ⟨hK.1, (conjugate_hom X σ (𝟙_ X.C) K).trans hK.2⟩

/-- Condensation and conjugation have the same objects, tensor product
and braiding. The identity equivalence avoids identifying choices of duals. -/
def localConjugateEquiv (σ : ℂ ≃+* ℂ) (K : X.C) [MonObj K]
    (hK : IsConnectedEtaleAlgebraObject ℂ K) :
    ModelEquivalence ((X.condense K hK).conjugate σ)
      ((X.conjugate σ).condense K (conjugate_etale (X := X) σ K hK)) := by
  letI := hK.1.1
  let modelLinear (Y : Witt.Model ℂ) : Linear ℂ Y.C := inferInstance
  let a := modelLinear ((X.condense K hK).conjugate σ)
  let b := modelLinear ((X.conjugate σ).condense K (conjugate_etale (X := X) σ K hK))
  refine @LinearBraidedEquivalence.mk ℂ _ (LocalModules K) (LocalModules K) _ _ _ _ _ _ _ a _ b
    CategoryTheory.Equivalence.refl (inferInstanceAs (𝟭 (LocalModules K)).Braided)
    (inferInstanceAs (𝟭 (LocalModules K)).Additive) ?_
  refine @CategoryTheory.Functor.Linear.mk ℂ _ (LocalModules K) (LocalModules K) _ _ _ _ a b _ ?_
  intro U V f r
  apply ObjectProperty.hom_ext
  apply Monad.Algebra.Hom.ext
  rfl

theorem IsingFactor.map_objects {Y : Witt.Model ℂ} (F : IsingFactor X b)
    (E : LinearBraidedEquivalence ℂ X.C Y.C) :
    (F.map (Y := Y) E).f = E.equiv.functor.obj F.f ∧
    (F.map (Y := Y) E).s = E.equiv.functor.obj F.s := ⟨rfl,rfl⟩

def extensionTransport {a : ℂ} (P : IsingExtension X a b)
    (σ : ℂ ≃+* ℂ)
    (G : IsingFactor ((X.conjugate σ).condense P.K (conjugate_etale (X := X) σ P.K P.hK)) (-σ b))
    (hf : G.f = P.F.f) (hs : G.s = P.F.s) :
    IsingExtension (X.conjugate σ) (σ a) (-σ b) := by
  let h := conjugate_etale (X := X) σ P.K P.hK
  refine ⟨P.K,h,G,P.r,(conjugate_hom X σ P.K P.K).trans P.normK,?_,?_,P.twistK,?_,?_⟩
  · rw [hf]
    exact (conjugate_hom X σ P.F.f.obj.A P.F.f.obj.A).trans P.normF
  · rw [hs]
    exact (conjugate_hom X σ P.F.s.obj.A P.F.s.obj.A).trans P.normS
  · rw [hf]
    exact P.twistF
  · rw [hs]
    exact conjugate_twist X σ P.F.s.obj.A P.r P.twistS

def modelObj {Y : Witt.Model ℂ} (E : ModelEquivalence X Y) (V : X.C) : Y.C :=
  E.equiv.functor.obj V

theorem localConjugateEquiv_obj (σ : ℂ ≃+* ℂ) (K : X.C) [MonObj K]
    (hK : IsConnectedEtaleAlgebraObject ℂ K) (Y : LocalModules K) :
    modelObj (X := (X.condense K hK).conjugate σ)
      (Y := (X.conjugate σ).condense K (conjugate_etale (X := X) σ K hK))
      (localConjugateEquiv (X := X) σ K hK) Y = Y := rfl

def spinSquared (F : IsingFactor X b) : Prop := fusionFPDim ℂ F.s ^ 2 = 2

theorem IsingFactor.conjugate_map (F : IsingFactor X b)
    (sq : spinSquared F) (σ : ℂ ≃+* ℂ) (neg : σ (Real.sqrt 2 : ℂ) = -(Real.sqrt 2 : ℂ))
    (Y : Witt.Model ℂ) (L : ModelEquivalence (X.conjugate σ) Y) :
    ∃ G : IsingFactor Y (-σ b),
      G.f = modelObj (X := X.conjugate σ) (Y := Y) L F.f ∧
      G.s = modelObj (X := X.conjugate σ) (Y := Y) L F.s := by
  let Q := F.conjugate sq σ neg
  exact ⟨Q.map (Y := Y) L,Q.map_objects (Y := Y) L⟩

/-- The ambient twist is conjugated without changing the pivot. -/
theorem IsingExtension.conjugate {a : ℂ} (P : IsingExtension X a b)
    (sq : spinSquared P.F)
    (σ : ℂ ≃+* ℂ) (neg : σ (Real.sqrt 2 : ℂ) = -(Real.sqrt 2 : ℂ)) :
    Nonempty (IsingExtension (X.conjugate σ) (σ a) (-σ b)) := by
  let h := conjugate_etale (X := X) σ P.K P.hK
  let L := localConjugateEquiv (X := X) σ P.K P.hK
  let Y := (X.conjugate σ).condense P.K h
  obtain ⟨G,hf,hs⟩ := P.F.conjugate_map sq σ neg Y L
  exact ⟨extensionTransport P σ G
    (hf.trans (localConjugateEquiv_obj (X := X) σ P.K P.hK P.F.f))
    (hs.trans (localConjugateEquiv_obj (X := X) σ P.K P.hK P.F.s))⟩

end CatLib.ModularHeight
