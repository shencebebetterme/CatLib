/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:24:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralPieces
public import CatLib.FusionCategory.Frobenius.PointPowers

/-! # Inertia on a point of a normalized mixed characteristic chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Mixed IsLocalRing
variable {N G : Type} [Field N] [Algebra ℂ N] [Group G]
    {V : ValuationSubring ℂ} {W : ValuationSubring N} {z y : Fin n → N}
    {ρ : G →* RingAut N} {m : ℕ} {a : Form n → Nˣ}
    {i : Choice (Form n)}

variable (T : Tame V W ρ z a m)



theorem fixes_power (h : Over ρ (fixedField ℂ z)) (g : G) (pos : 0 < m)
    (u : N) (a : u^m ∈ invariants ρ) :
    ρ (g^m) u = u := by
  by_cases e : u = 0
  · rw [e,map_zero]
  let F := fixedField ℂ z
  let σ : Gal(N/F) := AlgEquiv.ofRingEquiv (f := ρ g) fun x => (h.fixed _).mpr x.2 g
  have eq (r : ℕ) : ρ (g^r) u = (σ^r) u := by
    induction r with
    | zero => rw [pow_zero,pow_zero,map_one]; rfl
    | succ r ih => rw [pow_succ',map_mul,RingAut.mul_apply,ih,pow_succ',AlgEquiv.mul_apply]; rfl
  rw [eq]
  exact fixes_roots (g := σ) pos (Units.mk0 u e) ((h.fixed _).mp a)

variable [Finite G] [Infinite (ResidueField V)] {E : Type} [Field E]

include T in
theorem Tame.order (g : G)
    (ψ : integralRing (baseRing (scalar V N) (weight a) i) →+* E)
    (fix : ∀ u v : integralRing (baseRing (scalar V N) (weight a) i),
      ρ (g^m) u.val = v.val → ψ u = ψ v) : g^m = 1 := by
  obtain ⟨y,b,p,t⟩ := T.pieces i
  have h : g^m ∈ keeps ρ y := fun j => fixes_power T.gal g T.pos _ (T.base_fix i (p j))
  have s := t.free
  rw [piece_eq T.pos p] at s
  exact congrArg (fun a : keeps ρ y => a.val) (s E ψ ⟨_,h⟩ fix)

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
