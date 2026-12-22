/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:18:35 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.TowerFullness
public import CatLib.Modular.RibbonModularRelation

/-! # Separating the simple summands of a tensor power with twists -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "L" => SimpleClass C
variable {X Y Z : C}

/-- A linear algebra of endomorphisms, stated as a predicate on arrows
so that it can also be used with simultaneous realizations. -/
structure Closed (R : (X ⟶ X) → Prop) : Prop where
  id : R (𝟙 X)
  comp : ∀ {f g}, R f → R g → R (f ≫ g)
  add : ∀ {f g}, R f → R g → R (f + g)
  smul : ∀ (c : ℂ) {f}, R f → R (c • f)

namespace Closed
omit [BraidedCategory C]
variable {R : (X ⟶ X) → Prop} (h : Closed R)
include h
theorem zero : R 0 := by simpa using h.smul 0 h.id

theorem sub {f g} (a : R f) (b : R g) : R (f - g) := by
  simpa [sub_eq_add_neg] using h.add a (h.smul (-1) b)

theorem sum {I : Type*} [Fintype I] (v : I → (X ⟶ X)) (a : ∀ i, R (v i)) : R (∑ i, v i) := by
  suffices ∀ s : Finset I, R (∑ i ∈ s, v i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert i s n ih => rw [Finset.sum_insert n]; exact h.add (a _) ih

end Closed

variable {r : RibbonStructure C}
local notation "t" => twistScalar ℂ r

theorem eigen (r : RibbonStructure C) {i : L} (f : i.rep ⟶ X) :
    f ≫ r.θ.hom.app X = twistScalar ℂ r i • f := by
  exact (r.θ.hom.naturality f).trans (by
    change r.θ.hom.app i.rep ≫ f = _
    rw [← twistScalar_smul_id ℂ r i,Linear.smul_comp]
    exact congrArg (fun v => twistScalar ℂ r i • v) (id_comp f))

theorem spectral_fibre {R : (X ⟶ X) → Prop} (h : Closed R) (tw : R (r.θ.hom.app X))
    (i : L) :
    ∃ p : X ⟶ X, R p ∧ ∀ (j : L) (f : j.rep ⟶ X), f ≫ p = if t j = t i then f else 0 := by
  let θ : X ⟶ X := r.θ.hom.app X
  change R θ at tw
  let := SimpleClass.fintype ℂ C
  suffices ∀ s : Finset L, ∃ p : X ⟶ X, R p ∧
      ∀ j ∈ s, ∀ f : SimpleClass.rep j ⟶ X, f ≫ p = if t j = t i then f else 0 by
    obtain ⟨p,hp,e⟩ := this Finset.univ
    exact ⟨p,hp,fun j => e _ (Finset.mem_univ j)⟩
  intro s
  have aux (a : Finset L) : ∃ p : X ⟶ X, R p ∧
      (∀ (j : L), t j = t i → ∀ f : j.rep ⟶ X, f ≫ p = f) ∧
      ∀ j ∈ a, t j ≠ t i → ∀ f : SimpleClass.rep j ⟶ X, f ≫ p = 0 := by
    induction a using Finset.induction_on with
    | empty => exact ⟨_,h.id,fun _ _ _ => comp_id _,by simp⟩
    | insert k a _ ih =>
      obtain ⟨p,hp,fix,z⟩ := ih
      by_cases e : t k = t i
      · refine ⟨p,hp,fix,fun j hj ne => z j ?_ ne⟩
        exact (Finset.mem_insert.mp hj).resolve_left (ne ∘ (fun a => (congrArg (twistScalar ℂ r) a).trans e))
      let b : X ⟶ X := θ - t k • 𝟙 X
      have val (j : L) (f : j.rep ⟶ X) : f ≫ b = (t j - t k) • f := by
        unfold b
        rw [Preadditive.comp_sub,show f ≫ θ = t j • f from eigen r f,Linear.comp_smul,comp_id,sub_smul]
      refine ⟨_,h.smul (t i - t k)⁻¹ (h.comp hp (h.sub tw (h.smul (t k) h.id))),?_,?_⟩
      · intro j eq f
        change f ≫ ((t i - t k)⁻¹ • (p ≫ b)) = _
        rw [Linear.comp_smul,← assoc,fix j eq,val,eq,inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm e))]
      intro j hj ne f
      change f ≫ ((t i - t k)⁻¹ • (p ≫ b)) = _
      rw [Linear.comp_smul,← assoc]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [val j,sub_self,zero_smul,smul_zero]
      rw [z _ hj ne,zero_comp,smul_zero]
  obtain ⟨p,hp,fix,z⟩ := aux s
  refine ⟨p,hp,fun j hj f => ?_⟩
  split_ifs with eq
  · exact fix j eq f
  exact z j hj eq f

theorem spectral {R : (X ⟶ X) → Prop} (h : Closed R) (tw : R (r.θ.hom.app X))
    (sep : Function.Injective (twistScalar ℂ r)) (i : L) :
    ∃ p : X ⟶ X, R p ∧ ∀ (j : L) (f : j.rep ⟶ X), f ≫ p = if j = i then f else 0 := by
  obtain ⟨p,hp,e⟩ := spectral_fibre h tw i
  exact ⟨p,hp,fun j f => by simpa only [sep.eq_iff] using e j f⟩

omit [BraidedCategory C] in
/-- On a multiplicity-one channel, a pair of opposite arrows is a
scalar multiple of the corresponding spectral projector. -/
theorem channel_on {i : L} (m : Module.finrank ℂ (i.rep ⟶ Y) ≤ 1)
    (a : X ⟶ Y) (b : Y ⟶ X) (v : Y ⟶ i.rep) (w : i.rep ⟶ Y)
    (p : X ⟶ X) (proj : ∀ (j : L) (f : j.rep ⟶ Y),
      f ≫ b ≫ p = if j = i then f ≫ b else 0) :
    ∃ c : ℂ, a ≫ v ≫ w ≫ b = c • (a ≫ b ≫ p) := by
  by_cases z : w = 0
  · exact ⟨0,by simp [z]⟩
  have eq := le_antisymm m (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨w,z⟩)
  obtain ⟨c,h⟩ := (finrank_eq_one_iff_of_nonzero' w z).mp eq (w ≫ v ≫ w)
  refine ⟨c,?_⟩
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := ℂ) X)
  intro j f
  change f ≫ a ≫ v ≫ w ≫ b = f ≫ _
  rw [Linear.comp_smul,← assoc f a,← assoc f a,proj]
  split_ifs with e
  · subst j
    obtain ⟨d,hd⟩ := (finrank_eq_one_iff_of_nonzero' w z).mp eq (f ≫ a)
    rw [← hd,Linear.smul_comp,Linear.smul_comp,← assoc w v,← assoc,assoc w v,← h,
      Linear.smul_comp,smul_comm]
  have zero : (f ≫ a) ≫ v = 0 := by
    by_contra n
    have := isIso_of_hom_simple n
    apply e
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨asIso ((f ≫ a) ≫ v)⟩
  rw [← assoc,zero,zero_comp,smul_zero]

omit [BraidedCategory C] in
theorem channel {i : L} (m : Module.finrank ℂ (i.rep ⟶ Y) ≤ 1)
    (a : X ⟶ Y) (b : Y ⟶ X) (v : Y ⟶ i.rep) (w : i.rep ⟶ Y)
    (p : X ⟶ X) (proj : ∀ (j : L) (f : j.rep ⟶ X), f ≫ p = if j = i then f else 0) :
    ∃ c : ℂ, a ≫ v ≫ w ≫ b = c • (a ≫ b ≫ p) := by
  apply channel_on m a b v w p
  intro j f
  rw [← assoc,proj]

end CatLib.BraidTower
