/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:18:37 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.StrictCocycleWeights

/-! # Forward time on the parameter space of cocycles
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights Association Spectrum Pencil Family
variable {r n ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V H : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    {ρ : Representation ℂ (GroupOf r n) V} {D : Chart Growth.first (GroupOf r n)}
    {f : FreePair} {σ : GroupOf r n →ₜ* GroupOf r n}
    {B : H →ₗ[ℂ] adicCocycles κ.toRingHom ρ} {A : End ℂ H}


omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ H] in
theorem inverse_expands {T : End ℂ H} (e : A*T = 1)
    (h : ∀ a, A.HasEigenvalue a → ‖a‖ < 1) (z : ℂ) (t : T.HasEigenvalue z) :
    1 < ‖z‖ := by
  obtain ⟨x,hx⟩ := t.exists_hasEigenvector
  have p : z • A x = x := by rw [← map_smul,← hx.apply_eq_smul,← End.mul_apply,e,End.one_apply]
  have nz : z ≠ 0 := fun k => hx.2 (by simpa only [k,zero_smul] using p.symm)
  have m := h z⁻¹ (End.hasEigenvalue_of_hasEigenvector (x := x)
    ⟨End.mem_eigenspace_iff.mpr ((inv_smul_eq_iff₀ nz).mpr p.symm).symm,hx.2⟩)
  rwa [norm_inv,inv_lt_one₀ (norm_pos_iff.mpr nz)] at m

omit [FiniteDimensional ℂ H] in
theorem cocycle_power {T : End ℂ H} (i : Injective B)
    (e : ∀ g x, Family.value B (σ g) x = Family.value B g (T x)) (s : Surjective σ)
    (z : ℂ) (q : T.HasEigenvalue z) : ∃ m : ℕ, 0 < m ∧ Near κ (z^m) := by
  obtain ⟨x,hx⟩ := q.exists_hasEigenvector
  obtain ⟨g,hg⟩ := seen i hx.2
  have w := mt (forall_dual_apply_eq_zero_iff ℂ _).mp hg
  push Not at w
  obtain ⟨l,hl⟩ := w
  apply compact_power (f := fun g => l (Family.value B g x)) s
    (adicCocycles.continuous (B x) l) _ ⟨g,hl⟩
  intro a
  rw [e,hx.apply_eq_smul,map_smul,map_smul,smul_eq_mul]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ H] in
theorem forward_iterate {T : End ℂ H}
    (e : ∀ g x, Family.value B (σ g) x = Family.value B g (T x))
    (g) (k : ℕ) (x : H) :
    Family.value B (σ^[k] g) x = Family.value B g ((T^k) x) := by
  induction k generalizing x with
  | zero => rw [iterate_zero_apply,pow_zero,End.one_apply]
  | succ k ih => rw [iterate_succ_apply',e,ih,pow_succ,End.mul_apply]

theorem identity_pure : radial (1 : End ℂ V) = 1 := by
  apply LinearMap.ext
  intro x
  have h : x ∈ (1 : End ℂ V).maxGenEigenspace 1 :=
    End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr
      (by rw [End.one_apply,one_smul]))
  rw [radial_apply h,norm_one,Complex.ofReal_one,one_smul,End.one_apply]

theorem forward (t : Testing κ p r n D f σ) (q : D.GoodPrime p) (ne : ℓ ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (av : Avoids κ p ρ)
    (fix : ∀ g, ρ (σ g) = ρ g) (m : Presents B σ 1 A) (i : Injective B) :
    ∃ (T : End ℂ H) (k : ℕ), 0 < k ∧
    (∀ u, T.HasEigenvalue u → 1 < ‖u‖ ∧ Near κ u) ∧
    ∀ g j x, Family.value B (σ^[k*j] g) x = Family.value B g ((T^j) x) := by
  obtain ⟨C,y⟩ := m.unit
  have b : A*C.inv = 1 := by rw [← y,C.val_inv]
  have a (g) (x) : Family.value B (σ g) x = Family.value B g (C.inv x) := by
    have h := m.moves g (C.inv x)
    rw [End.one_apply,← End.mul_apply A,b,End.one_apply] at h
    exact h.symm
  obtain ⟨k,hk,r,_⟩ := expanding_powers
    (inverse_expands b (fun _ e => strictly_below t q ne c av fix m i e))
    (cocycle_power i a t.onto)
  exact ⟨C.inv^k,k,hk,r,fun g j x => by rw [forward_iterate a,pow_mul]⟩

end CatLib.Frobenius.Growth.Torus
