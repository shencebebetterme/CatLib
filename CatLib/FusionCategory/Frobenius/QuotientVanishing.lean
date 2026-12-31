/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:20:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicWeights
public import CatLib.FusionCategory.Frobenius.FrobeniusMap

/-! # First cohomology and purity tests under quotients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Weights
open Module LinearMap
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


variable {A B V L : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B] [AddCommGroup V] [Module ℂ V]
  [NormedField L] {κ : ℂ →+* L} {i : B →* A} {ρ : Representation ℂ A V}

variable {D E : Type} [Group D] [TopologicalSpace D] [Group E] [TopologicalSpace E]
  [CompactSpace D] [T2Space E] [IsTopologicalGroup E]
  {s : B →* D} {t : A →* E} {j : D →* E} {a : A}

theorem Vanish.quotient (F : FrobeniusMap i j s t)
    (h : Vanish F.source κ a) : Vanish F.target κ (t a) := by
  intro W _ _ _ σ c u x m
  by_contra ne
  have fixed (b : A) := F.transfer c b (l := 1) (x := x)
    ⟨End.mem_eigenspace_iff.mpr (by rw [m,one_smul]),ne⟩
  apply (fixed a).2
  apply h (F.cont c) u
  intro b
  exact (fixed b).apply_eq_smul.trans (one_smul _ _)

variable [FiniteDimensional ℂ V]

omit [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A] in
theorem norm_inverse_twist {τ : Representation ℂ A V} {z : ℂ}
    (e : ρ a⁻¹ = z • τ a⁻¹) (p : PureAt τ a⁻¹) :
    ∀ w ∈ (ρ a).charpoly.roots, ‖w‖ = ‖z‖⁻¹ := by
  intro w hw
  obtain ⟨v,hv⟩ := ((root_iff _ _).mp hw).exists_hasEigenvector
  have f : (w*z) • τ a⁻¹ v = v := by
    have m := ρ.inv_self_apply a v
    rwa [hv.apply_eq_smul,map_smul,e,LinearMap.smul_apply,smul_smul] at m
  have nz : w*z ≠ 0 := by
    intro eq
    rw [eq,zero_smul] at f
    exact hv.2 f.symm
  have eig : τ a⁻¹ v = (w*z)⁻¹ • v := by
    conv_rhs => rw [← f,inv_smul_smul₀ nz]
  have m := p (w*z)⁻¹ ((root_iff _ _).mpr
    (eigenvalue_of_vector (v := v) ⟨End.mem_eigenspace_iff.mpr eig,hv.2⟩))
  rw [norm_inv,inv_eq_one,norm_mul] at m
  exact eq_inv_of_mul_eq_one_left m

/- A common positive radius per degree gives the sign test, even
when the marked points have different degrees. -/
omit [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A] in
theorem same_of_radii [Nontrivial V] {S : Set A} {r : ℝ} (hr : 0 < r)
    (m : ∀ a ∈ S, ∃ n : ℕ, 0 < n ∧ ∀ w ∈ (ρ a).charpoly.roots, ‖w‖ = r^n) :
    (∀ x ∈ S, Below ρ x) ∨ (∀ x ∈ S, Lower ρ x ∧
      (PureAt ρ x → ∀ y ∈ S, PureAt ρ y)) := by
  rcases lt_or_ge r 1 with h|h
  · left
    intro x hx z hz
    obtain ⟨n,pos,v⟩ := m x hx
    rw [v z hz]
    exact pow_lt_one₀ hr.le h pos.ne'
  right
  intro x hx
  obtain ⟨n,pos,v⟩ := m x hx
  refine ⟨fun z hz => (v z hz).symm ▸ one_le_pow₀ h,?_⟩
  intro p y hy
  obtain ⟨z,hz⟩ := End.exists_eigenvalue (ρ x)
  have b := (root_iff _ _).mpr hz
  have eq : r = 1 := (pow_eq_one_iff_of_nonneg hr.le pos.ne').mp ((v z b).symm.trans (p z b))
  obtain ⟨k,_,l⟩ := m y hy
  intro t ht
  rw [l t ht,eq,one_pow]

end CatLib.Frobenius.External.Companion.Weights
