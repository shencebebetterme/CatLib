/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:15:08 +08:00
-/
import integrations.gln.FiberTrace
import CatLib.FusionCategory.Frobenius.CurveExpansion

/-! # A bound on H¹ for a pure system on a punctured curve

The arithmetic Frobenius acts on ordinary continuous cohomology. Its
eigenvalues on H⁰ have modulus one and those on H¹ have modulus at most
the inverse square root of the size of the constant field. The proof
uses a quotient representation and does not assume semisimplicity on
the geometric group.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Module

namespace AffineCurve

variable {A M V W : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ t : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact t.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ι : ℂ ≃+* PadicAlgCl t}
  {ρ : Representation ℂ A V} {τ : Representation ℂ A W}
  {i : M →* A} {C : AffineCurve i p} [T2Space A] [IsTopologicalGroup A]
  [CompactSpace M] [T2Space M]

namespace Constants

variable (F : C.Constants) (N : NormalInclusion i)

omit [Fact p.Prime] [T2Space A] [IsTopologicalGroup A] [CompactSpace M] [T2Space M] in
private theorem nz {m : Multiset ℂ} (h : ∀ z ∈ m, ‖z‖ = Nat.card C.k) : 0 ∉ m := by
  intro e
  have u := h 0 e
  rw [norm_zero] at u
  exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne') u.symm

theorem h1_estimate (th : CurveTheorems) (hp : ℓ ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ i))]
    {S : Submodule ℂ V} (b : IsCompl (pull ρ i).invariants S)
    {R : ℝ} (h : ∀ z ∈ (C.h0 N ρ F).charpoly.roots, ‖z‖ ≤ R)
    (Q : CurveExpansion (Nat.card C.k * R^2)
      (F.total (fun g => character (N.quotient b) g⁻¹))) :
    ∀ z ∈ (C.h1 N c F).charpoly.roots, (Nat.card C.k : ℝ) * ‖z‖ ^ 2 ≤ R^2 := by
  obtain ⟨Z,P,m,n,z,w,u⟩ := F.zeta κ th hp
  let zeta : CurveExpansion (Nat.card C.k) (F.total (fun _ => 1)) :=
    ⟨Z,P,n,z,nz (C := C) w,u⟩
  refine zeta.cohomology_bound Q (Nat.cast_pos.mpr Nat.card_pos)
    (by rw [Complex.ofReal_natCast]; exact m) (S := C.h0 N ρ F) (T := C.h1 N c F)
    h ((Group.isUnit (C.map F.lift)).map (N.coefficients ρ).h0) ?_ ?_
  · exact (Group.isUnit (C.map F.lift)).map
      ((N.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp N.continuous))
  · intro k hk
    rw [Complex.ofReal_natCast,← F.trace hp N c e k hk,F.split_sum N b hp k hk]

theorem h1_bound (th : CurveTheorems) (hp : ℓ ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ) (pure : C.Pure ρ)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ i))] :
    ∀ z ∈ (C.h1 N c F).charpoly.roots, (Nat.card C.k : ℝ) * ‖z‖ ^ 2 ≤ 1 := by
  obtain ⟨S,b⟩ := Submodule.exists_isCompl (pull ρ i).invariants
  have q : FiniteCoefficients κ (N.quotient b) := e.map (Diagonal.projectEnd b.symm) (fun _ => rfl)
  have u : C.Pure (N.quotient b) :=
    fun s hs g hg => ((pure s hs g hg).split (N.character b)).2
  obtain ⟨X,Y,nx,x,y,t⟩ := F.expansion th hp (N.quotient_continuous b c) q u
  have w : Nonempty (CurveExpansion ((Nat.card C.k : ℝ) * (1 : ℝ)^2)
      (F.total (fun g => character (N.quotient b) g⁻¹))) := by
    rw [one_pow,mul_one]
    exact ⟨⟨X,Y,nx,x,nz (C := C) y,t⟩⟩
  simpa only [one_pow] using F.h1_estimate N th hp c e b
    (fun z hz => (F.invariant_pure N hp pure z hz).le) w.some

theorem pure_comparison (th : CurveTheorems) (hp : ℓ ≠ p) (ht : t ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ)
    (d : PlaceContinuous ι.toRingHom τ) (f : FiniteCoefficients ι τ)
    (a : C.Pure ρ) (b : C.Pure τ) (h : C.Matches ρ τ)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ i))]
    [FiniteDimensional ℂ (adicH1 ι.toRingHom (pull τ i))] :
    (C.h0 N ρ F).charpoly = (C.h0 N τ F).charpoly ∧
      (C.h1 N c F).charpoly = (C.h1 N d F).charpoly := by
  have gt : 1 < (Nat.card C.k : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := C.k))
  have lt : ∀ z : ℂ, (Nat.card C.k : ℝ) * ‖z‖ ^ 2 ≤ 1 → ‖z‖ ≠ 1 := by
    intro z l eq
    rw [eq,one_pow,mul_one] at l
    exact gt.not_ge l
  exact separate_roots (C.comparison N hp ht c e d f h F) (fun z => ‖z‖ = 1)
    (F.invariant_pure N hp a) (fun z hz => lt z (F.h1_bound N th hp c e a z hz))
    (F.invariant_pure N ht b) (fun z hz => lt z (F.h1_bound N th ht d f b z hz))

end Constants
end AffineCurve
end CatLib.Frobenius.Gln
