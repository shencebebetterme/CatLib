/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:23:13 +08:00
-/
module

public import CatLib.Modular.WZW.AlcoveModular
public import CatLib.Modular.WZW.CharacterEvaluation
public import CatLib.Modular.CategoricalVerlinde
public import CatLib.Modular.RibbonModularRelation

/-! # Recovering Weyl characters by orthogonality

Assume the alcove is tensor closed in the trace quotient and its actual
dimensions equal the Weyl sine products. Categorical orthogonality then
forces the lower coefficients in every triangular character expansion to
vanish. This recovers the formal characters of the original simple modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

variable {t : DynkinType} {k : ℕ}
local notation "W" => Weight t k

private theorem actual_orthogonal {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] (r : RibbonStructure C) (hr : r.IsModular ℂ)
    (e : W ≃ SimpleClass C)
    (hs : ∀ i j : W, r.sMatrix ℂ (e i) (e j) = (i.qdim : ℂ) * j.actualCharacter i)
    (a b : W) (ne : a ≠ b) :
    ∑ i : W, ((i.qdim : ℂ) * a.actualCharacter i) *
      star ((i.qdim : ℂ) * b.actualCharacter i) = 0 := by
  let := Fintype.ofEquiv (Weight t k) e
  have eq := sMatrix_orthogonality r hr (e a) (e b)
  rw [ite_eq_right (e.injective.ne ne), ← Equiv.sum_comp e] at eq
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) eq
  rw [sMatrix_dual_left, sMatrix_swap r (e a), sMatrix_swap r (e b), hs, hs]
  rfl

private theorem coefficient_vanish (a b : W) (hb : b.HasAlcoveCharacter)
    (h : ∑ i : W, ((i.qdim : ℂ) * a.actualCharacter i) *
      star ((i.qdim : ℂ) * b.actualCharacter i) = 0) : a.characterCoefficient b = 0 := by
  let s := t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k)
  have he (i : W) : t.normalizedS k b i = (i.qdim : ℂ) * b.actualCharacter i * s := by
    rw [b.actualCharacter_eq i hb, t.character_alcove, mul_right_comm]
    exact (mul_div_cancel₀ _ (t.normalizedS_vacuum_ne_zero k i)).symm.trans (by
      rw [t.normalizedS_vacuum_qdim k i])
  rw [Weight.characterCoefficient, t.characterBasis_repr]
  calc
    _ = (∑ i : W, ((i.qdim : ℂ) * a.actualCharacter i) *
          star ((i.qdim : ℂ) * b.actualCharacter i)) * (s * star s) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he, t.normalizedS_vacuum_qdim, star_mul']
      unfold s
      ring
    _ = 0 := by rw [h,zero_mul]

/-- For the unitriangular character table, orthogonality implies the
cleared formal Weyl character identity at every label. -/
theorem characters_of_orthogonal
    (orth : ∀ a b : W, a ≠ b → ∑ i : W, ((i.qdim : ℂ) * a.actualCharacter i) *
      star ((i.qdim : ℂ) * b.actualCharacter i) = 0)
    (a : W) : a.HasAlcoveCharacter := by
  by_contra bad
  let s := Finset.univ.filter (fun b : W => ¬ b.HasAlcoveCharacter)
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image s (fun c => t.height c.degree)
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩
  apply (Finset.mem_filter.mp hb).2
  refine b.hasAlcoveCharacter_of_actualCharacter fun i => ?_
  rw [b.actualCharacter_lower, add_eq_left]
  refine Finset.sum_eq_zero fun c hc => ?_
  have lt := (Finset.mem_filter.mp hc).2.1
  have good : c.HasAlcoveCharacter := by
    by_contra h
    exact lt.not_ge (hmin c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have ne : b ≠ c := by rintro rfl; exact lt_irrefl _ lt
  rw [coefficient_vanish b c good (orth b c ne), zero_mul]

namespace LongestAction.SurvivingClosed
attribute [local instance] projectedTensorCategory
variable {h : t.LongestAction k} (hc : h.SurvivingClosed)
local instance (priority := high) : Abelian hc.Supported := hc.ribbonFusion.abelian

include hc in
theorem characters (hd : ∀ a : W, h.dimension a = (a.qdim : ℂ)) (a : W) :
    a.HasAlcoveCharacter := by
  refine characters_of_orthogonal
    (actual_orthogonal (RibbonCategory.ribbon (C := hc.Supported)) hc.modular.modular
      hc.alcoveLabels ?_) a
  intro i j
  rw [hc.alcove_sMatrix, hd]

end LongestAction.SurvivingClosed
end CatLib.WZW.DynkinType
