/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:37:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimeToQuotient

/-! # Recognizing a full procyclic subgroup

Inside a procyclic group of order prime to the residue characteristic,
a proper closed subgroup is contained in the subgroup of ℓ-th powers
for some other prime ℓ. This allows detection by individual Kummer
covers of prime degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {B : Type} [Group B] {y : B} {p : ℕ}

theorem power_divisor [Finite B] {L : Subgroup B} (bad : y ∉ L)
    (away : ¬ p ∣ Nat.card B) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p ∧ ∀ z : ℤ, y ^ z ∈ L → (ℓ : ℤ) ∣ z := by
  let o := (1 : B) • (QuotientGroup.mk (s := L) (1 : B))
  have e (b : B) : b • o = o ↔ b ∈ L := by
    simp only [o,one_smul]
    change QuotientGroup.mk (b * 1) = QuotientGroup.mk (1 : B) ↔ _
    rw [mul_one,QuotientGroup.eq,mul_one,Subgroup.inv_mem_iff]
  let d := Function.minimalPeriod (fun x : B ⧸ L => y • x) o
  have sub : d ∣ Nat.card B := MulAction.pow_smul_eq_iff_minimalPeriod_dvd.mp
    (by rw [pow_card_eq_one',one_smul])
  have ne : d ≠ 1 := by
    intro he
    have h := MulAction.pow_smul_eq_iff_minimalPeriod_dvd.mpr (show d ∣ 1 by rw [he])
    rw [pow_one,e] at h
    exact bad h
  obtain ⟨ℓ,hℓ,m⟩ := Nat.exists_prime_and_dvd ne
  refine ⟨ℓ,hℓ,fun eq => away (eq ▸ m.trans sub),fun z hz => ?_⟩
  exact (Int.natCast_dvd_natCast.mpr m).trans
    (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd.mp ((e _).mpr hz))

variable [TopologicalSpace B] [CompactSpace B] [IsTopologicalGroup B]
  [TotallyDisconnectedSpace B]

theorem procyclic_test (hp : p.Prime) (away : Away p B) {L : Subgroup B}
    (cl : IsClosed (L : Set B))
    (contained : (L : Set B) ⊆ closure (Subgroup.zpowers y : Set B))
    (detect : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
      ∃ x ∈ L, x ∉ closure (Subgroup.zpowers (y^ℓ) : Set B)) : y ∈ L := by
  by_contra bad
  let S := (L : Set B)ᶜ
  have m : 1 ∈ (fun b => y*b) ⁻¹' S := by
    rw [mem_preimage,mul_one]
    exact bad
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (cl.isOpen_compl.preimage (continuous_const.mul continuous_id)) m
  let f := QuotientGroup.mk' N.toSubgroup
  have ne : f y ∉ L.map f := by
    rintro ⟨x,hx,e⟩
    have hy : y⁻¹*x ∈ N := (QuotientGroup.eq.mp e.symm)
    exact (sub hy) (show y * (y⁻¹*x) ∈ L by rw [mul_inv_cancel_left]; exact hx)
  obtain ⟨ℓ,hℓ,d,v⟩ := power_divisor ne (away.order hp N)
  obtain ⟨x,hx,u⟩ := detect ℓ hℓ d
  let M := (L.map f).comap f
  have op : IsOpen (M : Set B) := Subgroup.isOpen_mono
    (H₁ := N.toSubgroup) (fun g hg => show f g ∈ L.map f by
      rw [show f g = 1 from (QuotientGroup.eq_one_iff _).mpr hg]
      exact Subgroup.one_mem _) N.isOpen
  apply u
  have mx : x ∈ M := (show f x ∈ L.map f from ⟨_,hx,rfl⟩)
  refine closure_mono ?_ (op.inter_closure ⟨mx,contained hx⟩)
  rintro _ ⟨hz,⟨a,rfl⟩⟩
  have m : f y ^ a ∈ L.map f := by rw [← map_zpow]; exact hz
  obtain ⟨b,rfl⟩ := v _ m
  exact ⟨b,by simp only [zpow_mul,zpow_natCast]⟩

end CatLib.Frobenius.External.Companion
