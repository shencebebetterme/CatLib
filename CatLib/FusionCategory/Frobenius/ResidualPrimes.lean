/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:52:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicPowers
public import CatLib.FusionCategory.Frobenius.FrobeniusPeriod

/-! # Avoiding the residual primes of a family

A compact p-adic linear group has no nontrivial pro-q elements for
all sufficiently large primes q. For irreducible groups this property
depends only on the character. Apply finiteness once to obtain a bound
uniform in the entire geometric family.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Filter Topology

variable {P B G V : Type} [Group P] [Group B] [Group G]
  [AddCommGroup V] [Module ℂ V] {p : ℕ} [Fact p.Prime] {q : ℕ}
  {κ : ℂ ≃+* PadicAlgCl p} {σ τ : Representation ℂ P V}

/-- No element of the image other than the identity has its successive
q-power iterates converging to the identity at this place. -/
def Avoids (κ : ℂ ≃+* PadicAlgCl p) (q : ℕ) (σ : Representation ℂ P V) : Prop :=
  ∀ x, (∀ f : Dual ℂ (End ℂ V), Tendsto (fun k : ℕ => κ (f (σ (x^(q^k)))))
    atTop (𝓝 (κ (f 1)))) → σ x = 1

theorem Avoids.pull (h : Avoids κ q σ) (s : B →* P) :
    Avoids κ q (Companion.pull σ s) := by
  intro x hx
  apply h (s x)
  intro f
  simp_rw [← map_pow]
  exact hx f

theorem avoids_of_pull {s : B →* P} (ds : Function.Surjective s)
    (h : Avoids κ q (pull σ s)) : Avoids κ q σ := by
  intro x hx
  obtain ⟨y,rfl⟩ := ds x
  apply h y
  intro f
  simpa only [map_pow] using! hx f

variable [FiniteDimensional ℂ V]

theorem Avoids.of_character (h : Avoids κ q σ) (irr : τ.IsIrreducible)
    (e : character τ = character σ) : Avoids κ q τ := by
  obtain ⟨u,hu⟩ := conjugate_of_trace τ σ irr (fun x => congrFun e x)
  have one : u.conj 1 = 1 := map_one u.conjRingEquiv
  intro x hx
  apply u.conj.injective
  rw [hu,one]
  apply h x
  intro f
  simp_rw [← hu]
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,one] using hx (f.comp u.conj.toLinearMap)

variable [TopologicalSpace P]

theorem eventually_avoids [CompactSpace P] [T2Space P] [IsTopologicalGroup P]
    [TotallyDisconnectedSpace P] (c : PlaceContinuous κ.toRingHom σ) :
    ∀ᶠ q : ℕ in atTop, q.Prime → Avoids κ q σ := by
  let b := Module.finBasis ℂ V
  let e : End ℂ V ≃+* Matrix _ _ (PadicAlgCl p) :=
    (LinearMap.toMatrixAlgEquiv b).toRingEquiv.trans κ.mapMatrix
  have ent (T : End ℂ V) (i j) : e T i j = κ (entry b (i,j) T) := by
    change κ (LinearMap.toMatrixAlgEquiv b T i j) = _
    rw [LinearMap.toMatrixAlgEquiv_apply]
    rfl
  have ce : Continuous fun x => e (σ x) := by
    apply continuous_matrix
    intro i j
    simp_rw [ent]
    exact c _
  obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (nearOne_open.preimage ce) (by
      change nearOne (e (σ 1))
      rw [map_one,map_one]
      intro i j
      simp)
  let m := Nat.card (P ⧸ H.toSubgroup)
  have pos : 0 < m := Nat.card_pos
  filter_upwards [eventually_gt_atTop p,eventually_gt_atTop m] with q hq hm prime x lim
  have hp := (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (Fact.out : p.Prime).pos hq)).symm
  have hn := (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos hm)).symm
  apply e.injective
  rw [map_one]
  apply power_limit hp hn
  · rw [← map_pow,← map_pow]
    apply hH
    exact (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_pow]; exact pow_card_eq_one')
  simp_rw [← map_pow]
  rw [← e.map_one]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp_rw [ent]
  exact lim _

variable (V κ) in
theorem eventually_avoids_family [Group.FG G] (S : Set G) {r : ℕ} (hr : 0 < r) :
    ∀ᶠ q : ℕ in atTop, q.Prime → ∀ ρ : Representation ℂ (geometric S r) V,
      Geometric κ.toRingHom ρ → Avoids κ q ρ := by
  have := (family_finite V S hr).to_subtype
  let e := restrictCharacter V S κ hr
  have fin := Set.finite_coe_iff.mp (Finite.of_injective e e.injective)
  have step : ∀ᶠ q : ℕ in atTop, ∀ χ ∈ geometricCharacters V κ.toRingHom (geometric S r),
      q.Prime → ∀ ρ : Representation ℂ (geometric S r) V,
        Geometric κ.toRingHom ρ → character ρ = χ → Avoids κ q ρ := by
    apply (eventually_all_finite fin).mpr
    rintro _ ⟨σ,h,rfl⟩
    filter_upwards [eventually_avoids h.cont] with q hq prime ρ hρ eq
    exact (hq prime).of_character hρ.irr eq
  filter_upwards [step] with q hq prime ρ hρ
  exact hq _ ⟨ρ,hρ,rfl⟩ prime ρ hρ rfl

end CatLib.Frobenius.External.Companion
