/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:10:48 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.CoverLayers
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-! # Self-extensions of simples from the two-step truncation -/

@[expose] public section
noncomputable section
namespace CatLib.Loewy
open CategoryTheory Limits Category ActionEnd
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]

variable [IsAlgClosed k]
local notation "B" => SimpleProjectiveCovers.choose k M
local notation "P" => SimpleProjectiveCovers.obj B
local notation "p" => SimpleProjectiveCovers.π B
local notation "Rad" => rad k M

open CategoryTheory.Abelian
variable (i : SimpleClass M)

/-- Maps to the simple top are multiples of its projective cover. -/
def coefficient : (P i ⟶ i.rep) ≃ₗ[k] k := by
  have dim := (B).finrank_hom_rep k (split_of_isAlgClosed M k) i i
  rw [ite_eq_left rfl] at dim
  refine (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (p i)) ⟨?_,?_⟩).symm
  · apply (injective_iff_map_eq_zero _).mpr
    exact fun a h => (smul_eq_zero.mp (show a • p i = 0 from h)).resolve_right (π_ne k i)
  exact (finrank_eq_one_iff_of_nonzero' _ (π_ne k i)).mp dim

/-- Composition gives a perfect pairing when the middle object is semisimple. -/
def topPairing {Y : M} (ss : IsFiniteSemisimple Y) :
    (Y ⟶ i.rep) ≃ₗ[k] Module.Dual k (P i ⟶ Y) := by
  let t : (Y ⟶ i.rep) →ₗ[k] Module.Dual k (P i ⟶ Y) :=
    { toFun := fun f => (coefficient k i).toLinearMap.comp (Linear.rightComp k (P i) f)
      map_add' := fun f g => LinearMap.ext fun a => by
        change coefficient k i (a ≫ (f + g)) = coefficient k i (a ≫ f) + coefficient k i (a ≫ g)
        rw [Preadditive.comp_add,map_add]
      map_smul' := fun r f => LinearMap.ext fun a => by
        change coefficient k i (a ≫ (r • f)) = r • coefficient k i (a ≫ f)
        rw [Linear.comp_smul,map_smul] }
  have z (f : Y ⟶ i.rep) (a : P i ⟶ Y) (h : t f a = 0) : a ≫ f = 0 :=
    (coefficient k i).map_eq_zero_iff.mp h
  suffices t.IsPerfPair from t.toPerfPair
  apply LinearMap.IsPerfPair.of_injective
  · apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra ne
    let := epi_of_nonzero_to_simple ne
    obtain ⟨a,ha⟩ := Projective.factors (p i) f
    exact π_ne k i (ha.symm.trans (z f a (by rw [hf]; rfl)))
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨_,V,s,⟨e⟩⟩ := ss
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro j
  rw [zero_comp,zero_comp,assoc]
  by_contra ne
  obtain ⟨g,hg⟩ := ((B).isCover i).factors_to_simple k (a ≫ e.hom ≫ biproduct.π V j)
  have ng : g ≠ 0 := by intro h; rw [h,comp_zero] at hg; exact ne hg.symm
  let := isIso_of_hom_simple ng
  apply ne
  apply (cancel_mono (inv g)).mp
  rw [zero_comp,assoc]
  exact z _ _ (show t.flip a _ = 0 by rw [ha]; rfl)

omit [IsAlgClosed k] in
def fromTop (X : M) : (top k X ⟶ i.rep) ≃ₗ[k] (X ⟶ i.rep) :=
  LinearEquiv.ofBijective (Linear.leftComp k _ (head k X))
    ⟨fun _ _ h => (cancel_epi (head k X)).mp h,
      fun f => factors k (first M k) (IsFiniteSemisimple.of_simple i.rep) f⟩

universe w
variable [HasExt.{w} M]

/-- The connecting map for the projective cover identifies first Ext
with maps from its radical to any simple object. -/
def radicalExt (L : M) [Simple L] :
    ((Rad).obj (P i) ⟶ L) ≃ₗ[k] Ext.{w} i.rep L 1 := by
  have z := kills k (IsFiniteSemisimple.of_simple i.rep) (p i)
  let S := ShortComplex.mk (inc k (P i)) (p i) z
  let := ((B).isCover i).epi
  have e : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ (by dsimp [S]; infer_instance) (by dsimp [S]; infer_instance)
    apply ShortComplex.exact_of_f_is_kernel
    refine KernelFork.IsLimit.ofι' (inc k (P i)) z fun {A} a ha => ?_
    exact ⟨_,((cover_radical k i a).mp ha).choose_spec⟩
  let l := e.extClass.precompOfLinear k L (add_zero 1)
  refine (Ext.linearEquiv₀ (R := k)).symm.trans (LinearEquiv.ofBijective l ⟨?_,?_⟩)
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := Ext.contravariant_sequence_exact₁ e L x (add_zero 1) hx
    obtain ⟨f,rfl⟩ := (Ext.linearEquiv₀ (R := k)).symm.surjective y
    rw [Ext.linearEquiv₀_symm_apply,Ext.mk₀_comp_mk₀,
      show S.f ≫ f = 0 from kills k (IsFiniteSemisimple.of_simple L) f,Ext.mk₀_zero]
  exact fun x => Ext.contravariant_sequence_exact₃ e L x
    (Ext.eq_zero_of_projective _) (add_zero 1)

/-- The dual of the diagonal part of rad/rad² is self-Ext. -/
def selfExt :
    Module.Dual k (P i ⟶ top k ((Rad).obj (P i))) ≃ₗ[k] Ext.{w} i.rep i.rep 1 :=
  (topPairing k i (Y := top k ((Rad).obj (P i))) (tau_mem k (first M k) _)).symm.trans
    ((fromTop k i _).trans (radicalExt k i _))

end CatLib.Loewy
