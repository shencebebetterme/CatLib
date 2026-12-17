/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:02:54 +08:00
-/
module

public import CatLib.Modular.WZW.ClosedSemisimple
public import CatLib.Modular.WZW.WallCharacter
public import CatLib.Modular.WZW.FundamentalSteps
public import CatLib.Modular.WZW.SurvivingSteps

/-! # Tensor closure across the first affine wall

Up to total level `k+1`, the type-one tensor product splits into simples
lying in the closed alcove. If the simples on the first affine wall have
zero dimension, their projections vanish. Closure therefore needs checking
only above `k+1`. In types A and C all fundamental labels have level one,
so there are no products left to check.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000
attribute [local instance] LongestAction.projectedTensorCategory Abelian.hasFiniteBiproducts
variable (t : DynkinType) (k : ℕ) (hk : 1 ≤ k)

/-- The closed-alcove representatives on the upper wall have zero pivotal dimension. -/
def FirstWallVanishing : Prop := ∀ a : Weight t (k+1), t.level a.val = k+1 →
  ((t.typeOnePivotal k).dim (a.closedModule hk)).asHom.hom.val.hom.hom (1 : ℂ) = 0

/-- The cleared Weyl identities on the first wall, using the level-`k` parameter. -/
def FirstWallCharacters : Prop := ∀ a : Weight t (k+1), t.level a.val = k+1 →
  letI := (a.closedModule hk).obj.p.basis.fintypeIndexOfRankLtAleph0
    (Module.rank_lt_aleph0 ℂ (a.closedModule hk).obj.obj.V)
  t.HasFormalCharacter k (a.closedModule hk).obj.p a.val

variable {t k hk}

theorem FirstWallCharacters.vanishing (hw : t.FirstWallCharacters k hk) :
    t.FirstWallVanishing k hk := by
  intro a ha
  let := (a.closedModule hk).obj.p.basis.fintypeIndexOfRankLtAleph0
    (Module.rank_lt_aleph0 ℂ (a.closedModule hk).obj.obj.V)
  exact typeOneDim_first_wall (Y := a.closedModule hk) _ ha (hw a ha)

namespace LongestAction
variable (h : t.LongestAction k) (hk : 1 ≤ k) (hz : t.FirstWallVanishing k hk)

local instance (priority := high) wallQuotientAbelian : Abelian h.AmbientQuotient :=
  h.projectedTensorCategory.abelian

include hz in
/-- A wall summand with the inherited ribbon structure projects to zero. -/
theorem firstWall_zero (a : Weight t (k+1)) (ha : t.level a.val = k+1)
    (hg : h.cactus.good (a.closedModule hk))
    (hr : h.balancing.ribbonObjects ⟨a.closedModule hk,hg⟩) :
    IsZero (h.ambientProjection.obj ⟨⟨a.closedModule hk,hg⟩,hr⟩) := by
  let X : h.RibbonAmbient := ⟨⟨a.closedModule hk,hg⟩,hr⟩
  have := h.cactus.preservesLimits
  have := h.balancing.ribbonObjects_preservesLimits
  let F := h.balancing.ribbonObjects.ι ⋙ h.cactus.good.ι
  have : Simple (F.obj X) := a.simple_closed hk
  have : Simple X := F.simple_of_simple_obj X
  apply (h.ambientCyclicTrace.isZero_project_iff (indecomposable_of_simple X)).mpr
  change (h.ambientRibbon.trace (𝟙 X)).asHom = 0
  rw [← zero_smul ℂ (𝟙 (𝟙_ h.RibbonAmbient)), h.ambientTrace_eq_smul_iff]
  rw [h.trace]
  have d := hz a ha
  change ((t.typeOnePivotal k).leftTrace (𝟙 (a.closedModule hk))).hom.val.hom.hom (1 : ℂ) = 0 at d
  rw [typeOneTrace] at d
  exact d

include hz in
/-- Lift the individual summands through the two full subcategories via their
split inclusions. A support test for the interior lines then covers the product. -/
theorem support_through_wall (S : Set (SimpleClass h.AmbientQuotient))
    (inside : ∀ (a : Weight t k) (hr : h.balancing.ribbonObjects (h.line a)),
      simpleSupport S (h.ambientProjection.obj ⟨h.line a,hr⟩))
    (a b : Weight t k) (ha : h.dimension a ≠ 0) (hb : h.dimension b ≠ 0)
    (le : t.level a.val + t.level b.val ≤ k+1) :
    simpleSupport S (h.projected a ha ⊗ h.projected b hb) := by
  obtain ⟨n,v,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a b le
  let X := h.ribbonLine a ha ⊗ h.ribbonLine b hb
  let V := fun j => (v j).closedModule hk
  let r (j : Fin n) : Retract (V j) X.obj.obj :=
    (show Retract (V j) (⨁ V) from
      ⟨biproduct.ι V j, biproduct.π V j, biproduct.ι_π_self _ _⟩).trans (Retract.ofIso e.symm)
  have hg (j : Fin n) : h.cactus.good (V j) :=
    h.cactus.good.prop_of_mono (r j).i X.obj.property
  have hr (j : Fin n) : h.balancing.ribbonObjects ⟨V j,hg j⟩ :=
    h.balancing.ribbonObjects.prop_of_mono
      (liftRetract h.cactus.good.ι ⟨V j,hg j⟩ X.obj (r j)).i X.property
  let W : Fin n → h.RibbonAmbient := fun j => ⟨⟨V j,hg j⟩,hr j⟩
  let F := h.balancing.ribbonObjects.ι ⋙ h.cactus.good.ι
  have d := (Resolves.biproduct (S := V) (id : Fin n → Fin n)).of_retract (Retract.ofIso e)
  have q := Resolves.of_fullyFaithful F W X d
  refine (q.map h.ambientProjection).support (fun j => ?_)
  by_cases hj : t.level (v j).val ≤ k
  · exact inside ⟨(v j).val,hj⟩ (hr j)
  have he := (v j).property
  have z := h.firstWall_zero hk hz (v j) (by omega) (hg j) (hr j)
  rintro i ⟨f,hf⟩
  exact (hf (z.eq_of_tgt f 0)).elim

section
variable (hw : ∀ a : Weight t k, a.HasAlcoveCharacter)
include hz

theorem tensor_support_through_wall (a b : Weight t k)
    (le : t.level a.val + t.level b.val ≤ k+1) :
    simpleSupport (h.support hw) (h.projectedAlcove hw a ⊗ h.projectedAlcove hw b) :=
  h.support_through_wall hk hz _ (fun x _ => h.projected_mem hw x)
    a b (h.dimension_ne_zero a (hw a)) (h.dimension_ne_zero b (hw b)) le

theorem surviving_support_through_wall (a b : h.Survivor)
    (le : t.level a.val.val + t.level b.val.val ≤ k+1) :
    simpleSupport h.survivingSupport (h.survivingLine a ⊗ h.survivingLine b) :=
  h.support_through_wall hk hz _ h.projected_mem_surviving
    a.val b.val a.property b.property le

theorem tensorClosed_iff_beyond_wall :
    h.TensorClosed hw ↔ ∀ (i : t.AllowedNode k) (a : Weight t k),
      k+1 < t.comark i.val + t.level a.val →
      simpleSupport (h.support hw)
        (h.projectedAlcove hw (t.fundamental k i) ⊗ h.projectedAlcove hw a) := by
  refine ⟨fun hc i a _ => hc _ _, fun step => ?_⟩
  apply (h.tensorClosed_iff_fundamental hw).mpr
  intro i a _
  rcases lt_or_ge (k+1) (t.comark i.val + t.level a.val) with hi | hi
  · exact step i a hi
  · exact h.tensor_support_through_wall hk hz hw _ _ (by simpa only [fundamental, level_single])

theorem survivingClosed_iff_beyond_wall :
    h.SurvivingClosed ↔
      ∀ (i : {j : t.AllowedNode k // h.dimension (t.fundamental k j) ≠ 0}) (a : h.Survivor),
      k+1 < t.comark i.val.val + t.level a.val.val →
      simpleSupport h.survivingSupport
        (h.survivingLine (h.survivingGenerator (t.fundamental k) i) ⊗ h.survivingLine a) := by
  refine ⟨fun hc i a _ => hc _ _, fun step => ?_⟩
  apply h.survivingClosed_iff_fundamental.mpr
  intro i a _
  rcases lt_or_ge (k+1) (t.comark i.val.val + t.level a.val.val) with hi | hi
  · exact step i a hi
  · exact h.surviving_support_through_wall hk hz _ _
      (by simpa only [survivingGenerator, fundamental, level_single])

theorem tensorClosed_of_comark_one (one : ∀ i, t.comark i = 1) : h.TensorClosed hw := by
  apply (h.tensorClosed_iff_beyond_wall hk hz hw).mpr
  intro i a hi
  rw [one] at hi
  exact ((Nat.not_lt.mpr ((Nat.add_le_add_left a.property 1).trans_eq (add_comm 1 k))) hi).elim

theorem survivingClosed_of_comark_one (one : ∀ i, t.comark i = 1) : h.SurvivingClosed := by
  apply (h.survivingClosed_iff_beyond_wall hk hz).mpr
  intro i a hi
  rw [one] at hi
  exact ((Nat.not_lt.mpr ((Nat.add_le_add_left a.val.property 1).trans_eq (add_comm 1 k))) hi).elim

end

section A
variable {n : ℕ} {hn : 1 ≤ n} (e : (A n hn).LongestAction k)
  (hw : ∀ a : Weight (A n hn) k, a.HasAlcoveCharacter)
  (hs : (A n hn).FirstWallVanishing k hk)
include hs

theorem tensorClosed_A : e.TensorClosed hw :=
  e.tensorClosed_of_comark_one hk hs hw (fun _ => rfl)

theorem survivingClosed_A : e.SurvivingClosed :=
  e.survivingClosed_of_comark_one hk hs (fun _ => rfl)

end A

section C
variable {n : ℕ} {hn : 2 ≤ n} (e : (C n hn).LongestAction k)
  (hw : ∀ a : Weight (C n hn) k, a.HasAlcoveCharacter)
  (hs : (C n hn).FirstWallVanishing k hk)
include hs

theorem tensorClosed_C : e.TensorClosed hw :=
  e.tensorClosed_of_comark_one hk hs hw (fun _ => rfl)

theorem survivingClosed_C : e.SurvivingClosed :=
  e.survivingClosed_of_comark_one hk hs (fun _ => rfl)

end C

end LongestAction
end CatLib.WZW.DynkinType
