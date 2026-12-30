/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:49:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArithmeticWeights

/-! # Reduction to special fibers in unbounded characteristics

The arithmetic group is built from one automorphism of a profinite
geometric group. The reduction point and auxiliary prime can be
chosen after the coefficient place is specified. Neither the finite
family of characters nor its common Frobenius period depends on them.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Filter NumberField IsDedekindDomain

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {S : Set G} {r : ℕ} {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}

variable (V ι) in
/-- Geometric input for one target place. For arbitrarily large
auxiliary primes p one can specialize in arbitrarily large characteristic
q with prime-to-q comparison on covers, a Frobenius action, sufficient
curves, congruences at the identity, and the two highest weights. -/
def FiniteFieldInput (S : Set G) (r : ℕ) : Prop :=
  ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (κ : ℂ ≃+* PadicAlgCl p),
    ∃ᶠ q : ℕ in atTop, ∃ (B : ProfiniteGrp) (s : geometric S r →* B) (φ : B ≃ₜ* B),
      q.Prime ∧ Continuous s ∧ Function.Surjective s ∧ OnCovers q s ∧
      ∀ A : ArithmeticAction (frobeniusPower φ (period V S r)),
        ∃ X : FrobeniusPoints A.Total, FiberTests V κ ι A X

variable [Group.FG G]

theorem FiniteFieldInput.specialization (h : FiniteFieldInput V ι S r) (hr : 0 < r) :
    Specialization V S r ι.toRingHom := by
  obtain ⟨p,⟨hp,κ,t⟩,good⟩ := (h.and_eventually (eventually_good V S hr)).exists
  obtain ⟨q,⟨B,s,φ,hq,c,surj,covers,test⟩,suit,gt⟩ :=
    (t.and_eventually ((eventually_suitable V κ S hr).and (eventually_gt_atTop ℓ))).exists
  have u : Comparison q s := ⟨hq,c,surj,covers.retains⟩
  have hl : ℓ.Coprime q := (hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Fact.out : ℓ.Prime).pos gt)).symm
  obtain ⟨A⟩ := ArithmeticAction.exists_of_dense _ u.dense (frobeniusPower φ (period V S r))
  obtain ⟨X,f⟩ := test A
  refine ⟨A.Total,inferInstance,inferInstance,inferInstance,A.embed.comp (s.comp (project S r)),
    X.tests f.curves.dense,PadicAlgCl p,inferInstance,inferInstance,inferInstance,
    κ.toRingHom,A.normal u.dense,?_,?_⟩
  · intro g hg
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,project_power S r hg,map_one,map_one]
  intro π adm
  obtain ⟨ρ,src⟩ := u.arithmetic hr good (suit hq) φ A adm
  exact ⟨ρ,f.transfer covers u (suit hq).1 hl hr adm src⟩

theorem integral_of_finite_fields {π : Representation ℂ G V} (adm : Admissible S r π)
    (hr : 0 < r) (F : TraceField π)
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∣ F.d →
      ∀ ι : ℂ ≃+* PadicAlgCl ℓ, FiniteFieldInput V ι S r)
    (g : G) : IsIntegral ℤ (character π g) :=
  integral_of_padic adm hr F (fun ℓ _ d ι => (h ℓ d ι).specialization hr) g

end CatLib.Frobenius.External.Companion

namespace CatLib.Frobenius.Sphere
open External External.Companion ColoredBraid Module
attribute [local instance] TraceField.nf

/-- Only the surviving configuration cases and the exceptional primes
of the trace field are relevant for the paper. -/
def PeriodicFiniteFields : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ w : Fin n → I,
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V), 4 ≤ finrank ℂ V → Profile.TraceCase ρ →
    ∀ r : ℕ, 0 < r → Admissible (twists (stabilizer w)) r ρ →
    (testWords ρ).Nonempty →
    ∀ F : TraceField ρ, ∀ v ∈ F.primes, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ↑ℓ ∈ v.asIdeal →
      ∀ ι : ℂ ≃+* PadicAlgCl ℓ, Above F v ι.toRingHom →
        FiniteFieldInput V ι (twists (stabilizer w)) r

theorem companions_of_finite_fields (h : PeriodicFiniteFields) : PeriodicCompanions := by
  intro I n hn w V _ _ _ ρ d test r hr adm words F v hv
  have := stabilizer_fg w
  apply atPrime_of_padic F v
  intro ℓ _ m ι place
  exact (h hn w ρ d test r hr adm words F v hv ℓ m ι place).specialization hr

theorem configuration_of_finite_fields (h : PeriodicFiniteFields) : ConfigurationIntegrality :=
  configuration_of_companions (companions_of_finite_fields h)

end CatLib.Frobenius.Sphere
