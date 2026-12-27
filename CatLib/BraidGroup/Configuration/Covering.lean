/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:33:11 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.Sorting
public import Mathlib.Topology.Covering.Basic

/-! # The covering of unordered configurations by ordered configurations

The open charts on which all strict coordinate inequalities persist provide
an atlas for the covering, including configurations with real-part ties.
-/

@[expose] public section

open Equiv Function Filter Topology

namespace CatLib.PlaneConfiguration

noncomputable section

variable {n : ℕ} {x y z : Unordered n} {p q : Perm (Fin n)}

def change (x y : Unordered n) : Perm (Fin n) := by
  classical
  exact if h : ∃ p, Refines x.val y.val p then h.choose else 1

lemma change_eq (h : Refines x.val y.val p) : change x y = p := by
  have he : ∃ p, Refines x.val y.val p := ⟨p, h⟩
  rw [change, dite_eq_left he]
  exact he.choose_spec.unique h (unordered_injective x)

@[simp] lemma change_self (x : Unordered n) : change x x = 1 :=
  change_eq (Refines.refl _)

lemma eventually_change (x : Unordered n) :
    ∀ᶠ y in 𝓝 x, Refines x.val y.val (change x y) := by
  filter_upwards [eventually_refines x] with y hy
  obtain ⟨p,h⟩ := hy
  rwa [change_eq h]

lemma change_trans (h : Refines x.val y.val p) (k : Refines y.val z.val q) :
    change x z = change y z * change x y := by
  rw [change_eq h, change_eq k, change_eq (h.trans k)]

def relabel (p : Perm (Fin n)) (x : Ordered n) : Ordered n :=
  ⟨x.val ∘ p, x.property.comp p.injective⟩

lemma continuous_relabel (p : Perm (Fin n)) : Continuous (relabel p) := by
  have hc : Continuous fun x : Ordered n => x.val ∘ p :=
    continuous_pi fun i => (continuous_apply (p i)).comp continuous_subtype_val
  exact hc.subtype_mk _

lemma preimage_image_sort (U : Set (Ordered n)) :
    sort ⁻¹' (sort '' U) = ⋃ p, relabel p ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    obtain ⟨q,hq⟩ := sort_eq_iff.mp (rfl : sort x = sort x)
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨p,hp⟩ := sort_eq_iff.mp e
      exact ⟨q⁻¹ * p, by rwa [show relabel (q⁻¹ * p) x = y by
        apply Subtype.ext; change x.val ∘ _ = y.val; rw [hq,hp]; funext i; simp]⟩
    · rintro ⟨p,hp⟩
      exact ⟨_,hp,sort_eq_iff.mpr ⟨q * p, by
        change x.val ∘ _ = _; rw [hq]; rfl⟩⟩

lemma isOpenMap_sort : IsOpenMap (sort (n := n)) := by
  intro U hU
  rw [isOpen_coinduced,preimage_image_sort]
  exact isOpen_iUnion fun p => hU.preimage (continuous_relabel p)

lemma isClosedMap_sort : IsClosedMap (sort (n := n)) := by
  intro U hU
  rw [isClosed_coinduced,preimage_image_sort]
  exact isClosed_iUnion_of_finite fun p => hU.preimage (continuous_relabel p)

theorem isLocalHomeomorph_sort : IsLocalHomeomorph (sort (n := n)) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  let U := {y : Ordered n | Refines x.val y.val 1}
  have hU : IsOpen U := isOpen_refines _ _
  refine ⟨U,hU.mem_nhds (Refines.refl _),
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_sort.comp continuous_subtype_val) ?_
      (isOpenMap_sort.comp hU.isOpenMap_subtype_val)⟩
  intro y z h
  obtain ⟨p,hp⟩ := sort_eq_iff.mp (show sort y.val = sort z.val from h)
  obtain ⟨q,hq⟩ := sort_eq_iff.mp (rfl : sort z.val = sort z.val)
  have hy : Refines x.val y.val.val 1 := y.property
  have hz : Refines x.val z.val.val 1 := z.property
  rw [hp] at hy
  rw [hq] at hz
  have hq' := Refines.unique (p := p) (q := q) (y := (sort z.val).val) hy hz x.property
  exact Subtype.ext (Subtype.ext (hp.trans (hq' ▸ hq.symm)))

theorem isCoveringMap_sort : IsCoveringMap (sort (n := n)) := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  refine isClosedMap_sort.isCoveringMapOn_of_isLocalHomeomorphOn ?_
    isLocalHomeomorph_sort.isLocalHomeomorphOn
  intro x _
  refine (Set.finite_range fun p => relabel p (ordered x)).subset ?_
  intro y hy
  obtain ⟨p,hp⟩ := sort_eq_iff.mp (show sort y = x from hy)
  exact ⟨p,Subtype.ext hp.symm⟩

def follow (x y : Unordered n) := y.val ∘ change x y

@[simp] lemma follow_self (x : Unordered n) : follow x x = x.val := by simp [follow]

lemma follow_continuousAt (h : Refines x.val y.val p) : ContinuousAt (follow x) y := by
  rw [ContinuousAt, tendsto_def]
  intro U hU
  obtain ⟨V,hVU,hV,hy⟩ := mem_nhds_iff.mp hU
  have hy' : y ∈ sort '' ({z : Ordered n | Refines x.val z.val 1} ∩ Subtype.val ⁻¹' V) := by
    rw [follow, change_eq h] at hy
    exact ⟨⟨_, (unordered_injective y).comp p.injective⟩,
      ⟨show Refines x.val (y.val ∘ p) 1 from h,hy⟩,sort_eq_iff.mpr ⟨p,rfl⟩⟩
  filter_upwards [(isOpenMap_sort _ ((isOpen_refines _ _).inter
      (hV.preimage continuous_subtype_val))).mem_nhds hy'] with z hz
  obtain ⟨w,⟨hw, hwV⟩,ew⟩ := hz
  obtain ⟨q,hq⟩ := sort_eq_iff.mp ew
  change Refines x.val w.val 1 at hw
  rw [hq] at hw
  change follow x z ∈ U
  rw [follow, change_eq (show Refines x.val z.val q from hw), ← hq]
  exact hVU hwV

end
end CatLib.PlaneConfiguration
