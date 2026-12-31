/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:03:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.AdicMatrices

/-! # Specializing continuous local systems
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}
open IsLocalRing External.Companion Filter Topology
variable {H : Type} [Group H] [TopologicalSpace H] [IsLocalRing R] {L : MRep H D R}
    {B : MRep G D R}
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {φ : TestPoint R ℓ}

theorem Adic.level_eq (a : Adic L) (n : ℕ) (x : H) :
    ∀ᶠ y in 𝓝 x, ∀ i j, L y i j - L x i j ∈ maximalIdeal R ^ n :=
  (a n x).mono fun _ t i j => Ideal.Quotient.eq.mp (Matrix.ext_iff.mpr t i j)

theorem Adic.residual (a : Adic L) (x : H) :
    ∀ᶠ y in 𝓝 x, scalar (residue R) L y = scalar (residue R) L x := by
  filter_upwards [a.level_eq 1 x] with y u
  exact Matrix.ext fun i j => Ideal.Quotient.eq.mpr (by simpa only [pow_one] using u i j)

theorem Adic.comp (a : Adic L) {P : Type} [Group P] [TopologicalSpace P] (f : P →ₜ* H) :
    Adic (L.comp f.toMonoidHom) :=
  fun n x => (f.continuous.tendsto x).eventually (a n (f x))

theorem Adic.scalar [IsLocalRing S] (a : Adic L) (f : R →+* S) [IsLocalHom f] :
    Adic (scalar f L) := by
  intro n x
  filter_upwards [a.level_eq n x] with y u
  apply Matrix.ext
  intro i j
  apply Ideal.Quotient.eq.mpr
  change f (L y i j) - f (L x i j) ∈ maximalIdeal S ^ n
  rw [← map_sub]
  exact (Ideal.pow_right_mono (map_maximalIdeal_le f) n)
    (show f _ ∈ Ideal.map f (maximalIdeal R) ^ n from by
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (u i j))

theorem Adic.continuous_entry (a : Adic L) (φ : TestPoint R ℓ) (i j : D) :
    Continuous fun g => φ.eval (L g i j) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨n,t⟩ := φ.small ε p
  filter_upwards [a.level_eq n x] with y e
  rw [dist_eq_norm,← map_sub]
  exact t _ (e i j)

def atPlace (κ : ℂ ≃+* PadicAlgCl ℓ) (φ : TestPoint R ℓ)
    (B : MRep G D R) : Representation ℂ G (D → ℂ) := linear (scalar (φ.complex κ) B)

theorem Adic.place (a : Adic L) (κ : ℂ ≃+* PadicAlgCl ℓ) (φ : TestPoint R ℓ) :
    PlaceContinuous κ.toRingHom (atPlace κ φ L) := by
  apply PlaceContinuous.of_tests (entry (Pi.basisFun ℂ D)) (entry_separates _)
  rintro ⟨i,j⟩
  have e (g) : κ.toRingHom (entry (Pi.basisFun ℂ D) (i,j) (atPlace κ φ L g)) =
      φ.eval (L g i j) := by
    change κ (atPlace κ φ L g (Pi.basisFun ℂ D j) i) = _
    rw [← matrices_apply,atPlace,matrices_linear,scalar_apply]
    exact κ.apply_symm_apply _
  simp_rw [e]
  exact a.continuous_entry φ i j


theorem Adic.dense_image (a : Adic L) {s : G →* H} (h : DenseRange s)
    (n : ℕ) (x : H) : ∃ g, (level R n).mapMatrix (L (s g)) = (level R n).mapMatrix (L x) := by
  obtain ⟨_,⟨g,rfl⟩,t⟩ := ((mem_closure_iff_frequently.mp (h x)).and_eventually (a n x)).exists
  exact ⟨g,t⟩

variable [IsAdicComplete (maximalIdeal R) R]

theorem Adic.spans (a : Adic L) {s : G →* H} (h : DenseRange s) {b : D → G}
    (u : Based b o (L.comp s)) : Based (s ∘ b) o L := by
  refine ⟨by rw [comp_apply,u.unit,map_one],u.action,fun x => all_matrices (fun n => ?_)⟩
  obtain ⟨g,e⟩ := a.dense_image h n x
  have t (i) : level R n (L x i o) = level R n (L (s g) i o) :=
    Matrix.ext_iff.mpr e.symm i o
  rw [← e]
  simp only [map_sum,map_smul_matrix,t]
  have r := congrArg (level R n).mapMatrix (u.expansion g)
  simp only [map_sum,map_smul_matrix] at r
  exact r

theorem Adic.ext {T : MRep H D R} (a : Adic L) (v : Adic T) {s : G →* H} (h : DenseRange s)
    (e : ∀ g, L (s g) = T (s g)) : L = T := by
  refine MonoidHom.ext fun x => all_matrices fun n => ?_
  obtain ⟨_,⟨g,rfl⟩,l,t⟩ :=
    ((mem_closure_iff_frequently.mp (h x)).and_eventually ((a n x).and (v n x))).exists
  exact l.symm.trans ((congrArg (level R n).mapMatrix (e g)).trans t)

theorem Adic.infinite {s : G →* H} (a : Adic L) (h : DenseRange s)
    (t : (range L).Infinite) : (range (L.comp s)).Infinite := by
  intro f
  have k (x : H) : L x ∈ range (L.comp s) := by
    by_contra d
    have m (M : range (L.comp s)) : ∃ n,
        (level R n).mapMatrix M.val ≠ (level R n).mapMatrix (L x) := by
      by_contra! w
      exact d ((all_matrices w) ▸ M.property)
    choose n ne using m
    have := f.to_subtype
    have w := eventually_all.mpr (fun M => a (n M) x)
    obtain ⟨_,⟨g,rfl⟩,q⟩ := ((mem_closure_iff_frequently.mp (h x)).and_eventually w).exists
    let M : range (L.comp s) := ⟨_,mem_range_self g⟩
    exact ne M (q M)
  exact t (f.subset (range_subset_iff.mpr k))
end CatLib.Frobenius.Deformation
