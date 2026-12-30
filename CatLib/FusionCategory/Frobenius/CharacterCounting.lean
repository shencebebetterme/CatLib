/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:04:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CharacterSeparation
public import CatLib.FusionCategory.Frobenius.FiniteRigidCharacters
public import CatLib.FusionCategory.Frobenius.TraceDenominators

/-! # Counting companions and bounding the traces at a place

Compare the counting argument in Esnault–Groechenig, §3. A matching
arithmetic system for each member of a finite family gives a permutation
on geometric characters. Compactness then bounds every power trace at the
second place. Neither a lattice at the second place nor bijectivity of the
companion correspondence is part of the input.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module NumberField IsDedekindDomain

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

def character (ρ : Representation ℂ G V) (g : G) := LinearMap.trace ℂ V (ρ g)

variable {A : Type} [Group A] [TopologicalSpace A]
  {K : Type} [Field K] [TopologicalSpace K] [T2Space K]
  {L : Type} [NormedField L] {κ : ℂ →+* K} {ι : ℂ →+* L}
  {s : G →* A} {D : Set A} {T : Set (G → ℂ)}

/-- Arithmetic extensions at two coefficient places. After identifying
the two abstract fields of coefficients, only traces on the dense test
set (the Frobenius conjugacy classes in the application) must agree. -/
structure Matches (s : G →* A) (D : Set A) (κ : ℂ →+* K) (ι : ℂ →+* L)
    (T : Set (G → ℂ)) (ρ τ : Representation ℂ A V) (χ : G → ℂ) : Prop where
  original : character (pull ρ s) = χ
  source : ContinuousAtPlace κ ρ
  target : ContinuousAtPlace ι τ
  det : determinantFinite τ
  irr : (pull τ s).IsIrreducible
  member : character (pull τ s) ∈ T
  agree : ∀ a ∈ D, character ρ a = character τ a

theorem exhaustive (hs : NormalImage s) (dense : Dense D) (fin : T.Finite)
    (matchings : ∀ χ ∈ T, ∃ ρ τ : Representation ℂ A V, Matches s D κ ι T ρ τ χ)
    {χ : G → ℂ} (hχ : χ ∈ T) :
    ∃ τ : Representation ℂ A V, ContinuousAtPlace ι τ ∧ character (pull τ s) = χ := by
  classical
  have := fin.to_subtype
  choose ρ τ h using fun x : T => matchings x.val x.property
  let f (x : T) : T := ⟨_,(h x).member⟩
  have inj : Function.Injective f := by
    intro x y e
    have ht : ∀ g, character (τ x) (s g) = character (τ y) (s g) :=
      fun g => congrFun (congrArg Subtype.val e) g
    apply Subtype.ext
    rw [← (h x).original, ← (h y).original]
    exact funext (separate hs dense (h x).target (h y).target (h x).det (h y).det (h x).irr
      (h x).source (h y).source (h x).agree (h y).agree ht)
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj ⟨χ,hχ⟩
  exact ⟨τ x,(h x).target,congrArg Subtype.val hx⟩

theorem bounded [CompactSpace A] (hs : NormalImage s) (dense : Dense D) (fin : T.Finite)
    (matchings : ∀ χ ∈ T, ∃ ρ τ : Representation ℂ A V, Matches s D κ ι T ρ τ χ)
    {χ : G → ℂ} (hχ : χ ∈ T) : ∃ C : ℝ, ∀ g, ‖ι (χ g)‖ ≤ C := by
  obtain ⟨τ,h,rfl⟩ := exhaustive hs dense fin matchings hχ
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (h (LinearMap.trace ℂ V)).continuousOn
  exact ⟨C,fun g => hC (s g) (Set.mem_univ _)⟩

variable {σ : Representation ℂ G V} (F : TraceField σ)
attribute [local instance] TraceField.nf

/-- A coefficient embedding above v. We only use its unit ball and
the existence of a topologically nilpotent nonzero rational integer. -/
structure Above (v : HeightOneSpectrum (𝓞 F.K)) (ι : ℂ →+* L) : Prop where
  small : ∃ p : ℕ, 0 < p ∧ ‖(p : L)‖ < 1
  unit : ∀ x : F.K, ‖ι x.val‖ ≤ 1 → v.valuation F.K x ≤ 1

omit [FiniteDimensional ℂ V] in
theorem boundedAt_of_norm {v : HeightOneSpectrum (𝓞 F.K)} (hv : Above F v ι)
    (bound : ∃ C : ℝ, ∀ g, ‖ι (character σ g)‖ ≤ C) (g : G) : F.BoundedAt g v := by
  obtain ⟨p,hp,small⟩ := hv.small
  obtain ⟨C,hC⟩ := bound
  have hpos : 0 < C+1 := by linarith [norm_nonneg (ι (character σ 1)),hC 1]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hpos) small
  refine ⟨(p : 𝓞 F.K)^n,pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne'),fun m => hv.unit _ ?_⟩
  have e : (((((p : 𝓞 F.K)^n : 𝓞 F.K) : F.K) * F.value (g^m) : F.K) : ℂ) =
      (p : ℂ)^n * character σ (g^m) := by
    rw [show (((p : 𝓞 F.K)^n : 𝓞 F.K) : F.K) = (p : F.K)^n by norm_cast]
    rfl
  rw [e,map_mul,map_pow,map_natCast,norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_left ((hC _).trans (le_add_of_nonneg_right zero_le_one))
    (pow_nonneg (norm_nonneg _) _)).trans (by
      rw [← one_div] at hn
      exact (lt_div_iff₀ hpos).mp hn |>.le)

end CatLib.Frobenius.External.Companion
