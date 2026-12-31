/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:15:50 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.PrincipalPhases

/-! # Principal iterates of eigenvalues on compact spaces

A continuous eigenfunction for a surjection on a compact space has
local unit eigenvalue. Two close values on the orbit of a point of
maximum norm give a power in the logarithm domain.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
local notation "K" => PadicAlgCl ℓ

theorem compact_power {G : Type*} [TopologicalSpace G] [CompactSpace G]
    {σ : G → G} (s : Surjective σ) {f : G → ℂ} (c : Continuous (fun g => κ (f g)))
    {u : ℂ} (e : ∀ g, f (σ g) = u * f g) (w : ∃ g, f g ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ Near κ (u^m) := by
  obtain ⟨g,hg⟩ := w
  let r (g) := ‖κ (f g)‖
  obtain ⟨x,_,m⟩ := isCompact_univ.exists_isMaxOn ⟨g,mem_univ _⟩ c.norm.continuousOn
  have pos : 0 < r x :=
    lt_of_lt_of_le (norm_pos_iff.mpr ((map_ne_zero_iff κ κ.injective).mpr hg)) (m (mem_univ _))
  have v : ‖κ u‖ * r x = r x := by
    apply le_antisymm
    · have h : r (σ x) ≤ r x := m (mem_univ _)
      simpa only [r,e,map_mul,norm_mul] using h
    · obtain ⟨y,hy⟩ := s x
      have h : r (σ y) = ‖κ u‖ * r y := by simp only [r,e,map_mul,norm_mul]
      rw [hy] at h
      exact h.trans_le (mul_le_mul_of_nonneg_left (m (mem_univ _)) (norm_nonneg _))
  have a : ‖κ u‖ = 1 := mul_right_cancel₀ pos.ne' (v.trans (one_mul _).symm)
  have nz : κ u ≠ 0 := norm_ne_zero_iff.mp (a ▸ one_ne_zero)
  have hx : κ (f x) ≠ 0 := norm_pos_iff.mp pos
  have seq (j : ℕ) : κ u ^ j * κ (f x) ∈ range (fun g => κ (f g)) := by
    refine ⟨σ^[j] x,?_⟩
    have h (k : ℕ) : f (σ^[k] x) = u^k * f x := by
      induction k with
      | zero => rw [iterate_zero_apply,pow_zero,one_mul]
      | succ k ih => rw [iterate_succ_apply',e,ih,pow_succ',mul_assoc]
    dsimp only
    rw [h,map_mul,map_pow]
  obtain ⟨_,_,l,t,p⟩ := (isCompact_range c).tendsto_subseq
    (x := fun j => κ u ^ j * κ (f x)) seq
  obtain ⟨j,b⟩ := Metric.cauchySeq_iff.mp p.cauchySeq
    (‖(ℓ:K)‖ * r x) (mul_pos ell_pos pos)
  have d := b (j+1) (by omega) j (by omega)
  have lt := t (Nat.lt_succ_self j)
  refine ⟨l (j+1) - l j,Nat.sub_pos_of_lt lt,?_⟩
  let z i := κ u ^ l i * κ (f x)
  have a' : ‖z j‖ = r x := by simp only [z,r,norm_mul,norm_pow,a,one_pow,one_mul]
  have k : κ (u ^ (l (j+1)-l j)) = z (j+1) / z j := by
    dsimp only [z]
    rw [map_pow,pow_sub₀ _ nz lt.le,mul_div_mul_right _ _ hx,div_eq_mul_inv]
  change dist (z (j+1)) (z j) < _ at d
  rw [dist_eq_norm] at d
  rw [Near,Principal,k,div_sub_one (norm_pos_iff.mp (a'.symm ▸ pos)),norm_div,a',
    div_lt_iff₀ pos]
  exact d

theorem common_power {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : End ℂ V} (e : ∀ u, T.HasEigenvalue u → ∃ m : ℕ, 0 < m ∧ Near κ (u^m)) :
    ∃ m : ℕ, 0 < m ∧ ∀ u, T.HasEigenvalue u → Near κ (u^m) := by
  let s := T.charpoly.roots.toFinset
  have h (u) : u ∈ s ↔ T.HasEigenvalue u := by
    rw [End.hasEigenvalue_iff_isRoot_charpoly,← Polynomial.mem_roots (LinearMap.charpoly_monic T).ne_zero]
    exact Multiset.mem_toFinset
  choose m p q using fun u : s => e u ((h u).mp u.property)
  refine ⟨∏ u, m u,Finset.prod_pos fun u _ => p u,fun u hu => ?_⟩
  let i : s := ⟨u,(h u).mpr hu⟩
  obtain ⟨k,t⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [t,pow_mul]
  exact (q i).pow k

end CatLib.Frobenius.Growth.Torus
