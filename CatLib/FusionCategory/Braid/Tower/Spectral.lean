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

/-- Lagrange projector for the eigenvalue `c`. Repetitions in the list of
eigenvalues are harmless. The formula makes sense over different categories
with the same scalar field. -/
def interpolate (θ : X ⟶ X) (c : ℂ) : List ℂ → (X ⟶ X)
  | [] => 𝟙 X
  | b :: bs => if c = b then interpolate θ c bs else
      (c - b)⁻¹ • ((θ + (-b) • 𝟙 X) ≫ interpolate θ c bs)

omit [BraidedCategory C] in
theorem Closed.interpolate {R : (X ⟶ X) → Prop} (h : Closed R) {θ : X ⟶ X} (hw : R θ)
    (c : ℂ) (bs : List ℂ) : R (BraidTower.interpolate θ c bs) := by
  induction bs with
  | nil => exact h.id
  | cons b bs ih =>
    rw [BraidTower.interpolate]
    split
    · exact ih
    exact h.smul _ (h.comp (h.add hw (h.smul _ h.id)) ih)

omit [BraidedCategory C] in
theorem interpolate_on {θ : X ⟶ X} {a c : ℂ} (f : Y ⟶ X) (w : f ≫ θ = a • f)
    (bs : List ℂ) (e : a = c ∨ a ∈ bs) :
    f ≫ interpolate θ c bs = if a = c then f else 0 := by
  induction bs with
  | nil =>
    have eq := e.resolve_right (List.not_mem_nil)
    rw [interpolate,comp_id,ite_eq_left eq]
  | cons b bs ih =>
    rw [interpolate]
    simp only [List.mem_cons] at e
    by_cases h : c = b
    · rw [ite_eq_left h]
      apply ih
      rcases e with eq | eq | mem
      · exact .inl eq
      · exact .inl (eq.trans h.symm)
      exact .inr mem
    rw [ite_eq_right h,Linear.comp_smul,← assoc,Preadditive.comp_add,w,Linear.comp_smul,
      comp_id,neg_smul,← sub_eq_add_neg,← sub_smul,Linear.smul_comp]
    by_cases ha : a = c
    · rw [ih (.inl ha),ite_eq_left ha,ha,inv_smul_smul₀ (sub_ne_zero.mpr h)]
    rw [ite_eq_right ha]
    rcases e.resolve_left ha with rfl | hm
    · rw [sub_self,zero_smul,smul_zero]
    rw [ih (.inr hm),ite_eq_right ha,smul_zero,smul_zero]

theorem spectral_fibre {R : (X ⟶ X) → Prop} (h : Closed R) (tw : R (r.θ.hom.app X))
    (i : L) :
    ∃ p : X ⟶ X, R p ∧ ∀ (j : L) (f : j.rep ⟶ X), f ≫ p = if t j = t i then f else 0 := by
  let := SimpleClass.fintype ℂ C
  let bs := (Finset.univ.image (twistScalar ℂ r)).toList
  refine ⟨_,h.interpolate tw (t i) bs,fun j f => interpolate_on f (eigen r f) bs (.inr ?_)⟩
  exact Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))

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
