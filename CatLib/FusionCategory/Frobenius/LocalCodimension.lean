/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:25:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkKernel

/-! # Joint codimension on a set containing six consecutive marks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

local notation "K" => markKernel β

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem codimension_of_vanishing (size : 6 ≤ S.card)
    {P : Finset S} {i j : S} (hi : i ∈ P) (hj : j ∈ P) (ne : i ≠ j) (rank : ¬ Thin (F i j))
    (vanish : ∀ (t : S → ℂ) (u : B × ℂ), (∑ k, t k • v k) = u → u ∈ K P →
      t i = 0 → t j = 0 → ∀ k ∈ P, t k = 0) :
    finrank ℂ (K P) + P.card ≤ finrank ℂ B + 1 := by
  let L := (P.erase i).erase j
  let t : ↥L → S := Subtype.val
  have inj : Function.Injective t := Subtype.val_injective
  have mem (k : ↥L) : t k ∈ P ∧ t k ≠ i ∧ t k ≠ j := by
    have h := k.property
    simp only [L,Finset.mem_erase] at h
    exact ⟨h.2.2,h.2.1,h.1⟩
  have miss (a : S) (h : a = i ∨ a = j) : a ∉ Set.range t := by
    rintro ⟨k,rfl⟩
    exact h.elim (mem k).2.1 (mem k).2.2
  have li := independent_omissions B w.level w.ok size w.irr β w.localize w.fail x
    w.omitMark t inj (miss i (.inl rfl))
  change LinearIndependent ℂ (v ∘ t) at li
  let A := Submodule.span ℂ (Set.range (v ∘ t))
  have inf : A ⊓ K P = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    obtain ⟨s,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu.1
    let r := Function.extend t s (fun _ => 0)
    have off (k) (hk : k ∉ Set.range t) : r k = 0 := Function.extend_apply' s (fun _ => 0) k hk
    have sum : (∑ k, r k • v k) = u := by
      rw [← eq]
      symm
      refine Fintype.sum_of_injective t inj _ _ ?_ ?_
      · intro k hk
        rw [off k hk,zero_smul]
      intro k
      rw [show r (t k) = s k from inj.extend_apply _ _ _]
      rfl
    have zero := vanish r u sum hu.2 (off i (miss _ (.inl rfl))) (off j (miss _ (.inr rfl)))
    change u = 0
    rw [← eq]
    apply Finset.sum_eq_zero
    intro k _
    rw [← show r (t k) = s k from inj.extend_apply _ _ _,zero _ (mem k).1,zero_smul]
  have sup : A ⊔ K P ≤ LinearMap.ker (F i j) := by
    apply sup_le _ (fun _ h => h i j hi hj)
    unfold A
    rw [Submodule.span_le]
    rintro _ ⟨k,rfl⟩
    exact w.support i j _ (mem k).2.1 (mem k).2.2
  have eq := Submodule.finrank_sup_add_finrank_inf_eq A (K P)
  rw [inf,finrank_bot,show finrank ℂ A = P.card - 1 - 1 by
    unfold A
    rw [finrank_span_eq_card li,Fintype.card_coe]
    unfold L
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,hj⟩),Finset.card_erase_of_mem hi]] at eq
  have h := Submodule.finrank_mono sup
  have a := LinearMap.finrank_range_add_finrank_ker (F i j)
  rw [finrank_prod,finrank_self] at a
  unfold Thin at rank
  omega

theorem kernel_codimension (size : 6 ≤ S.card)
    {a b c d e f : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) (de : Gap d e) (ef : Gap e f)
    {P : Finset S} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hf : f ∈ P) :
    finrank ℂ (K P) + P.card ≤ finrank ℂ B + 1 := by
  have a₁ := ab.lt
  have b₁ := bc.lt
  have c₁ := cd.lt
  have d₁ := de.lt
  have e₁ := ef.lt
  obtain ⟨i,j,hi,hj,ne,rank,mid⟩ :
      ∃ i j : S, i ∈ P ∧ j ∈ P ∧ i ≠ j ∧ ¬ Thin (F i j) ∧ (i = c ∨ j = d) := by
    by_cases l : Thin (F a d)
    · by_cases u : Thin (F b d)
      · by_cases z : Thin (F c e)
        · exact ⟨c,f,hc,hf,by grind,w.obstruction ab bc cd de ef l u z,.inl rfl⟩
        exact ⟨c,e,hc,he,by grind,z,.inl rfl⟩
      exact ⟨b,d,hb,hd,by grind,u,.inr rfl⟩
    exact ⟨a,d,ha,hd,by grind,l,.inr rfl⟩
  apply w.codimension_of_vanishing size hi hj ne rank
  intro t u sum fix zi zj
  exact w.fixed_zero ab bc cd de ef (P := fun k => k ∈ P) ha hb hc hd he hf fix sum
    (by rcases mid with rfl|rfl <;> simp [*])

end WindowWitness
end CatLib.Frobenius.External.Chord
