/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:57:08 +08:00
-/
module

public import CatLib.Modular.WZW.AdjointVanishing

/-! # Support of products with the adjoint

Only the actual wall summands and the exceptional top summand have to
be discarded. In particular, when the adjoint is a summand of its
square, the first-wall condition alone suffices.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] Abelian.hasFiniteBiproducts projectedTensorCategory
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
local instance (priority := high) : Abelian h.AmbientQuotient := h.projectedTensorCategory.abelian

variable (hk : 1 ≤ k) (a b : Weight t k) (hb : b.val = t.adjointLabel)
local notation "P" => h.ambientProjection
local notation "z" => a.alcoveVector ⊗ₜ[ℂ] b.alcoveVector
local notation "A" => h.projected a (h.dimension_nonzero a)
local notation "B" => h.projected b (h.dimension_nonzero b)
local notation "T" => a.integrableModule ⊗ b.integrableModule

include hb in
private theorem adjointPiece_closed
    {n : ℕ} (W : Fin n → t.TypeOneModules k) (d : ∀ j, Indecomposable (W j))
    (e : (T) ≅ ⨁ W) (i : Fin n)
    (hi : (e.hom ≫ biproduct.π W i).hom.val.hom.hom (z) = 0) :
    ∃ c : Weight t (k+1), Nonempty (W i ≅ c.closedModule hk) := by
  have w : BoundedAbove (W i) (k+1) := by
    by_contra hw
    obtain ⟨u,hu⟩ := a.adjoint_outer_mono b hb (biproduct.ι W i ≫ e.inv) hw
    have eq : (biproduct.ι W i ≫ e.inv) ≫ (e.hom ≫ biproduct.π W i) = 𝟙 _ := by simp
    have hz : u = 0 := by
      rw [← hu] at hi
      exact (congrArg (fun f : W i ⟶ W i => f.hom.val.hom.hom u) eq).symm.trans hi
    rw [hz,map_zero] at hu
    exact (a.alcoveVector_highest.tensor b.alcoveVector_highest).ne_zero hu.symm
  have : FiniteDimensional ℂ (End (W i)) := End.linearEquiv.symm.finiteDimensional
  have : Simple (W i) :=
    (image_simple_or_zero ℂ (𝟭 _) (d i) (w.semisimple_closed hk)).resolve_right (d i).1
  exact w.simple_closed hk

include hb in
theorem surviving_adjoint_support_of (hz : a.WallSummandsVanish hk b)
    (hv : t.level a.val = k → ∀ {n : ℕ} (W : Fin n → t.TypeOneModules k),
      (∀ j, Indecomposable (W j)) → ∀ (e : (T) ≅ ⨁ W) (i : Fin n),
      (e.hom ≫ biproduct.π W i).hom.val.hom.hom (z) ≠ 0 → t.probeValue k (W i) 0 = 0) :
    simpleSupport h.survivingSupport ((A) ⊗ (B)) := by
  by_cases ha : t.level a.val = k
  · obtain ⟨n,W,d,⟨e⟩⟩ := (LocallyFinite.finite_length ℂ (T)).exists_indecomposable_decomposition
    refine (h.productResolution a b W e).support fun j => ?_
    by_cases hj : (e.hom ≫ biproduct.π W j).hom.val.hom.hom (z) = 0
    · rcases h.productPiece_closed hk a b hz W e j (adjointPiece_closed hk a b hb W d e j hj)
        with q|⟨c,⟨f⟩⟩
      · rintro i ⟨g,hg⟩
        exact (hg (q.eq_of_tgt _ _)).elim
      exact (simpleSupport h.survivingSupport).prop_of_mono f.hom
        (h.surviving_mem ⟨c,h.dimension_nonzero c⟩)
    have q := (h.projected_zero_iff_probe (h.productPiece a b W e j) (d j)).mpr (hv ha W d e j hj)
    rintro i ⟨g,hg⟩
    exact (hg (q.eq_of_tgt _ _)).elim
  have le : t.level a.val + t.level b.val ≤ k+1 := by
    rw [hb,t.level_adjointLabel]
    have := a.property
    omega
  obtain ⟨n,f,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a b le
  refine h.surviving_support_of_decomposition hk ⟨a,h.dimension_nonzero a⟩
    ⟨b,h.dimension_nonzero b⟩ f e fun i hi => ?_
  exact hz (f i) hi ⟨productRetract a b (fun j => (f j).closedModule hk) e i⟩

include hb in
theorem surviving_adjoint_support
    (r : Nonempty (Retract b.integrableModule (b.integrableModule ⊗ b.integrableModule)))
    (hz : a.WallSummandsVanish hk b) :
    simpleSupport h.survivingSupport ((A) ⊗ (B)) :=
  h.surviving_adjoint_support_of hk a b hb hz (fun ha => h.adjoint_top_vanish hk a b ha hb r hz)

end CatLib.WZW.DynkinType.LongestAction
