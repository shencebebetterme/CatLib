/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:26:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicEmbeddings
public import CatLib.FusionCategory.Frobenius.CompanionReduction

/-! # A common auxiliary prime for the rigid character family

The level and the group are fixed. Almost every rational prime works
for every admissible representation at once, with any identification of
coefficient fields. At a target prime the identification may instead be
prescribed by the place whose denominators we wish to bound.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Filter NumberField IsDedekindDomain

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {S : Set G} {r : ℕ} {σ : Representation ℂ G V}

theorem norm_away {p d : ℕ} [hp : Fact p.Prime] (e : ℂ →+* PadicAlgCl p)
    (hd : ¬p ∣ d) {x : ℂ} (h : x ∈ integralAway d) : ‖e x‖ ≤ 1 := by
  obtain ⟨m,hm⟩ := h
  have hu : ‖(d : PadicAlgCl p)‖ = 1 := by
    simpa only [map_natCast] using (norm_algebraMap' (PadicAlgCl p) (d : ℚ_[p])).trans
      (Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hd))
  simpa only [map_mul,map_pow,map_natCast,norm_mul,norm_pow,hu,one_pow,one_mul] using
    norm_integral e hm

variable [Group.FG G]

theorem Admissible.traceField (h : Admissible S r σ) (hr : 0 < r) :
    Nonempty (TraceField σ) := by
  have := h.irr
  exact traceField_nonempty σ (algebraic_character σ
    (fun g hg => Periodic.quasiUnipotent ⟨r,hr,h.power g hg⟩) h.rig)

variable (V) in
def GoodPrime (S : Set G) (r p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (κ : ℂ ≃+* PadicAlgCl p) (σ : Representation ℂ G V),
    Admissible S r σ → ∀ g, ‖κ (character σ g)‖ ≤ 1

variable (V S) in
theorem eventually_good (hr : 0 < r) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], GoodPrime V S r p := by
  have all : ∀ᶠ p : ℕ in atTop, ∀ χ ∈ family V S r,
      ∀ [Fact p.Prime], ∀ (κ : ℂ ≃+* PadicAlgCl p) g, ‖κ (χ g)‖ ≤ 1 := by
    apply (eventually_all_finite (family_finite V S hr)).mpr
    rintro _ ⟨π,hπ,rfl⟩
    obtain ⟨F⟩ := hπ.traceField hr
    filter_upwards [eventually_gt_atTop F.d] with p hp inst κ g
    exact norm_away κ.toRingHom (Nat.not_dvd_of_pos_of_lt F.pos hp) (F.away g)
  filter_upwards [all] with p hp inst κ σ h
  exact hp (character σ) ⟨σ,h,rfl⟩ κ

variable (V S) in
theorem exists_good (hr : 0 < r) (n : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), n < p ∧ GoodPrime V S r p := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_good V S hr)
  obtain ⟨p,h,hp⟩ := Nat.exists_infinite_primes (max (n+1) b)
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p,‹Fact p.Prime›,(le_max_left _ _).trans h,hb p ((le_max_right _ _).trans h)⟩

attribute [local instance] TraceField.nf

omit [Group.FG G] [FiniteDimensional ℂ V] in
theorem atPrime_of_padic (F : TraceField σ) (v : HeightOneSpectrum (𝓞 F.K))
    (sp : ∀ (p : ℕ) [Fact p.Prime], (p : 𝓞 F.K) ∈ v.asIdeal →
      ∀ ι : ℂ ≃+* PadicAlgCl p, Above F v ι.toRingHom → Specialization V S r ι.toRingHom) :
    AtPrime S r F v := by
  obtain ⟨p,hp,m⟩ := rational_prime v
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι,h,_⟩ := above_prime F v m
  exact ⟨PadicAlgCl p,inferInstance,ι.toRingHom,h,sp p m ι h⟩

/-- Integrality for every element. Only finitely many rational primes
need a companion construction, even without the configuration reductions. -/
theorem integral_of_padic (h : Admissible S r σ) (hr : 0 < r)
    (F : TraceField σ) (sp : ∀ (p : ℕ) [Fact p.Prime], p ∣ F.d →
      ∀ ι : ℂ ≃+* PadicAlgCl p, Specialization V S r ι.toRingHom)
    (g : G) : IsIntegral ℤ (character σ g) := by
  apply F.integral_of_bounded g
  intro v hv
  apply local_bound hr h F
  apply atPrime_of_padic F v
  intro p hp m ι _
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top' (Nat.prime_iff_prime_int.mp hp.out)).mpr
      (by simpa using m)
  have hd : (F.d : ℤ) ∈ Ideal.span {(p : ℤ)} := by
    rw [Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)})]
    simpa using (show (F.d : 𝓞 F.K) ∈ v.asIdeal from hv)
  exact sp p (by exact_mod_cast Ideal.mem_span_singleton.mp hd) ι

end CatLib.Frobenius.External.Companion
