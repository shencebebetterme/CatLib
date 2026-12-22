/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:06:20 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Phases
public import CatLib.TensorCategory.Braided.ThreeStrands
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects

/-! # A channel basis of three-input operations at G₂ level three -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open Category BraidedCategory MonoidalLinear ThreeStrands
open scoped Classical

abbrev J := line 5

def unitIso : line 0 ≅ 𝟙_ S := by
  unfold line
  rw [label_zero]
  exact fusionUnitClassRepIso ℂ

theorem outgoing (i : I) : Module.finrank ℂ (line i ⊗ J ⟶ J) = 1 := by
  rw [← simple_hom_finrank_swap ℂ]
  exact (count i 5 5).trans ((show ∀ i, table i 5 5 = 1 by decide +kernel) i)

structure Channels where
  inc : ∀ i, line i ⟶ J ⊗ J
  proj : ∀ i, J ⊗ J ⟶ line i
  retr : ∀ i, inc i ≫ proj i = 𝟙 _
  out : ∀ i, line i ⊗ J ⟶ J
  nz : ∀ i, out i ≠ 0

theorem channels : Nonempty Channels := by
  choose inc h using fun i => Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (line i ⟶ J ⊗ J) by rw [square]; decide)
  choose proj retr using fun i =>
    (IsMultifusionCategory.semisimple (k:=ℂ) _).simple_map_retract (h i)
  choose out nz using fun i => Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (line i ⊗ J ⟶ J) by rw [outgoing]; decide)
  exact ⟨inc,proj,retr,out,nz⟩

namespace Channels
variable (c : Channels)

theorem inc_ne (i) : c.inc i ≠ 0 := by
  intro h
  have e := c.retr i
  rw [h,zero_comp] at e
  exact id_nonzero _ e.symm

theorem proj_ne (i) : c.proj i ≠ 0 := by
  intro h
  have e := c.retr i
  rw [h,comp_zero] at e
  exact id_nonzero _ e.symm

theorem orth {i j : I} (h : i ≠ j) : c.inc i ≫ c.proj j = 0 := by
  by_contra n
  let _ := isIso_of_hom_simple n
  apply h
  apply labels.injective
  simpa only [line,SimpleClass.of_rep] using
    SimpleClass.of_eq_iff.mpr ⟨asIso (c.inc i ≫ c.proj j)⟩

theorem total : ∑ i, c.proj i ≫ c.inc i = 𝟙 (J ⊗ J) := by
  apply Semisimple.map_ext_simple (𝟭 S) (IsMultifusionCategory.semisimple (k:=ℂ) _)
  intro j f
  obtain ⟨i,rfl⟩ := labels.surjective j
  obtain ⟨x,rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ (c.inc_ne i)).mp (square i) f
  change (x • c.inc i) ≫ _ = (x • c.inc i) ≫ _
  rw [Linear.smul_comp,Linear.smul_comp,Preadditive.comp_sum,Finset.sum_eq_single i]
  · rw [←assoc,c.retr,id_comp,comp_id]
  · intro j _ h
    rw [←assoc,c.orth (Ne.symm h),zero_comp]
  · simp

def path (i : I) : V J := c.proj i ▷ J ≫ c.out i

theorem restrict (i j : I) :
    c.inc i ▷ J ≫ c.path j = if i=j then c.out i else 0 := by
  rw [path,←comp_whiskerRight_assoc]
  split
  · subst j; rw [c.retr,id_whiskerRight,id_comp]
  · next h => rw [c.orth h]; simp

theorem expand (v : V J) :
    ∃ x : I → ℂ, ∑ i, x i • c.path i = v := by
  choose x h using fun i => (finrank_eq_one_iff_of_nonzero' _ (c.nz i)).mp (outgoing i)
    (c.inc i ▷ J ≫ v)
  refine ⟨x,?_⟩
  simp only [path,←Linear.comp_smul,h,←comp_whiskerRight_assoc,←Preadditive.sum_comp,
    ←sum_whiskerRight,c.total,id_whiskerRight,id_comp]

def basis : Module.Basis I ℂ (V J) := by
  refine Module.Basis.mk (v:=c.path) (Fintype.linearIndependent_iff.mpr ?_) ?_
  · intro x e i
    have h := congrArg (fun f : V J => c.inc i ▷ J ≫ f) e
    simp only [Preadditive.comp_sum,Linear.comp_smul,c.restrict,smul_ite,smul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,comp_zero] at h
    exact (smul_eq_zero.mp h).resolve_right (c.nz i)
  · intro v _
    obtain ⟨x,rfl⟩ := c.expand v
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))

theorem basis_apply (i) : c.basis i = c.path i := Module.Basis.mk_apply _ _ _

theorem coord (i : I) (v : V J) :
    c.inc i ▷ J ≫ v = c.basis.coord i v • c.out i := by
  have h := congrArg (fun f : V J => c.inc i ▷ J ≫ f) (c.basis.sum_repr v)
  simp only [Preadditive.comp_sum,Linear.comp_smul,c.basis_apply,c.restrict,smul_ite,smul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h
  exact h.symm

end Channels
end CatLib.WZW.ExceptionalThree
