/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:47:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeInertia
public import CatLib.FusionCategory.Frobenius.FrobeniusLifts

/-! # Removing extra divisors preserves the leading spectrum

The loops removed from the larger open are tested at closed points
of arbitrary degrees. The same argument allows further pro-p relations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000


variable {A B Q U V : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [Group Q] [TopologicalSpace Q] [Group U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V]
  {j : B →* A} {k : Q →* U} {s : B →* Q} {t : A →* U} {ρ : Representation ℂ U V}
  {D : Set B} {q p ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

omit [TopologicalSpace B] [TopologicalSpace Q] in
theorem InvariantProjections.of_surjective {α : Representation ℂ Q V}
    (e : Function.Surjective s) (h : InvariantProjections α) :
    InvariantProjections (pull α s) := by
  intro H n
  obtain ⟨P,m,b,a⟩ := h (H.map s) (n.map s e)
  refine ⟨P,fun v x => m v ⟨_,x.val,x.property,rfl⟩,?_,fun g => a (s g)⟩
  intro v hv
  apply b v
  rintro ⟨_,x,hx,rfl⟩
  exact hv ⟨x,hx⟩

namespace FrobeniusMap

variable (F : FrobeniusMap j k s t) {E : Set (U × ℕ)} {a : A}

/-- Frobenius at the extra divisor acts on its inertia by the
cardinality of the residue field. Its image on the larger open is
the ordinary point test at that closed point. -/
def DivisorTests (D : Set B) (E : Set (U × ℕ)) (q : ℕ) (a : A) : Prop :=
  ∀ x ∈ D, ∃ (n : ℕ) (b : B), 0 < n ∧
    F.source.action (j b * a^n) x = x^(q^n) ∧ (t (j b * a^n),n) ∈ E

variable [T2Space A] [IsTopologicalGroup A] [CompactSpace B]
  [T2Space U] [IsTopologicalGroup U] [CompactSpace Q] [T2Space Q]
  [FiniteDimensional ℂ V]

theorem shrink_roots (h : TameKernel p s D) (hp : ℓ.Coprime p) (hq : 1 < q)
    (tests : F.DivisorTests D E q a) (c : PlaceContinuous κ.toRingHom ρ)
    (pur : PureOver E ρ)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ k))]
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull (pull ρ t) j))] :
    (F.target.firstRoots c (t a)).filter (fun z => middleRadius q ≤ ‖z‖) =
      (F.source.firstRoots (F.cont c) a).filter (fun z => middleRadius q ≤ ‖z‖) := by
  have comm := (F.restriction ρ).natural (κ := κ.toRingHom)
    ((F.cont c).comp F.source.continuous) (c.comp F.target.continuous)
    (F.source.coefficients (pull ρ t)) (F.target.coefficients ρ) a (t a) (fun _ => rfl)
    (fun b => by rw [NormalInclusion.coefficients_act,F.action,map_inv]; rfl)
  refine leading_of_injection (F.injective ρ κ.toRingHom) comm ?_
  intro l large w m
  obtain ⟨z,rfl⟩ := adicCocycles.onto w
  refine F.mem_range_of_residues h hp z ?_
  intro x hx
  obtain ⟨n,b,hn,e,pt⟩ := tests x hx
  by_contra ne
  have ev := F.residue_eigenvector c (u := j b * a^n) (l := l^n) (z := z)
    (by rw [map_mul,F.source.h1_trivial (F.cont c),one_mul,map_pow]
        exact power_mod_range comm m n) (h.kill x hx) e ne
  have abs := pur _ _ pt _ ((Polynomial.mem_roots (ρ _).charpoly_monic.ne_zero).mpr
    ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mp (eigenvalue_of_vector ev)))
  rw [Nat.cast_pow,← mul_pow,norm_pow] at abs
  have unit := (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (abs.trans (one_pow n).symm)
  exact large.not_gt (middleRadius_gt_one_div hq unit)

end FrobeniusMap

end CatLib.Frobenius.External.Companion
