/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:34:40 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Conjugacy

/-! # Test objects with a prescribed flux or weight -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec SubgroupDatum
open scoped Classical TensorProduct
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {G k : Type} [Group G] [Field k]
local notation "V" => Untwisted k G
local notation "Z" => Center (Untwisted k G)
local notation "h₀" => trivialTwist k G
open FusionCenter DoubleTriple Limits BraidedAutEquivClass
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
variable [Fintype G] [IsAlgClosed k] [CharZero k]
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := k) G)
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "Sub" => ClosedSimpleClasses k (Center (Untwisted k G))
local notation "N" => trivial_normalized (𝕜 := k) G

omit [Fintype G] [IsAlgClosed k] [CharZero k] in
theorem shift_weight (a : G) (t : k) (ht : t ^ orderOf a = 1) [Finite G] :
    ∃ f : G → k, f 1 = 1 ∧ ∀ x, f (a*x) = t*f x := by
  let H := Subgroup.zpowers a
  have p (x : G) (hx : x ∈ H) : ∃ i : ℕ, a^i = x := mem_powers_iff_mem_zpowers.mpr hx
  choose m e using p
  let f (x : G) : k := if h : x ∈ H then t ^ m x h else 0
  have d (i : ℕ) : f (a^i) = t^i := by
    have h : a^i ∈ H := H.pow_mem (Subgroup.mem_zpowers _) i
    unfold f
    rw [dite_eq_left h]
    exact pow_eq_pow_of_modEq (pow_eq_pow_iff_modEq.mp (e _ h)) ht
  refine ⟨f,by simpa using d 0,fun x => ?_⟩
  by_cases h : x ∈ H
  · obtain ⟨i,rfl⟩ := (show ∃ i : ℕ, a^i = x from ⟨m x h,e x h⟩)
    rw [← pow_succ',d,d,pow_succ']
  have ne : a*x ∉ H := fun w => h ((H.mul_mem_cancel_left (Subgroup.mem_zpowers _)).mp w)
  simp [f,ne,h]

theorem regular_weight (a : G) (t : k) (ht : t ^ orderOf a = 1) :
    ∃ W : Z, (S₀).property W ∧ Weight W a t := by
  let P := diagonal kˣ (⊥ : Subgroup G)
  refine ⟨P.regularObject (h₀) (N),?_,?_⟩
  · rw [canonical_diagonal,subcategory_property _ (N)]
    exact P.regular_mem (h₀) (N)
  obtain ⟨f,hf,d⟩ := shift_weight a t ht
  let v : P.regularFiber 1 := ⟨f,fun h => (h P.K.one_mem).elim,by
    intro x y hy
    obtain rfl := Subgroup.mem_bot.mp (show y ∈ (⊥ : Subgroup G) from hy)
    simp only [doubleTheta,mul_one,div_one]
    rfl⟩
  refine ⟨v,fun h => one_ne_zero (hf.symm.trans
    (congrArg (fun w : P.regularFiber 1 => w.val 1) h)),?_⟩
  refine (P.regular_transport (h₀) (N) a (show 1*a=a*1 by simp) v).trans ?_
  apply Subtype.ext
  funext y
  change (doubleTheta (fun _ _ _ : G => (1 : kˣ)) 1 a y : kˣ).val * f (a*y) = t*f y
  simp [doubleTheta,d]

theorem simple_flux (S : Sub) {Y : Center (Untwisted k G)} (h : S.property Y) {a : G}
    (f : HasFlux Y a) : ∃ W : Z, Simple W ∧ S.property W ∧ HasFlux W a := by
  let F := Center.forget (V)
  obtain ⟨n,B,hB,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) Y
  let i := F.mapIso e ≪≫ F.mapBiproduct B
  obtain ⟨z,nz⟩ := (hasFlux_iff_map (h₀) Y a).mp f
  have t : ∃ j, z ≫ i.hom ≫ biproduct.π (F.obj ∘ B) j ≠ 0 := by
    by_contra! bad
    apply nz
    apply (cancel_mono i.hom).mp
    apply biproduct.hom_ext
    intro j
    rw [Category.assoc,bad,zero_comp,zero_comp]
  obtain ⟨j,hj⟩ := t
  exact ⟨B j,hB j,S.property.prop_of_mono (biproduct.ι B j ≫ e.inv) h,
    (hasFlux_iff_map (h₀) (B j) a).mpr ⟨_,hj⟩⟩

variable (k) in
theorem diagonal_test
    (R : Subgroup G) [R.Normal] [IsMulCommutative R] (a : G) (ha : a ∈ R) :
    ∃ Y : Center (Untwisted k G), Simple Y ∧
      ((diagonal kˣ R).subcategory (trivialTwist k G)).property Y ∧ HasFlux Y a := by
  let P := diagonal kˣ R
  let n := trivial_normalized (𝕜 := k) G
  exact simple_flux _ (by rw [subcategory_property _ n]; exact P.regular_mem _ n)
    ((P.regular_support _ n a).mpr ha)

end CatLib.TwistedGradedVec