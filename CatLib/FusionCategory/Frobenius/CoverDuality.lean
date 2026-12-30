/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:12:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResiduePowers
public import CatLib.FusionCategory.Frobenius.ShapiroWeights
public import CatLib.FusionCategory.Frobenius.SmallExtension

/-! # Detecting a weight by passing to a finite cover

Restriction preserves a nonzero class. Kill all bounded inertia
on the cover and apply the residue bound with any allowed power
of Frobenius. The resulting lower bound descends to the original
eigenvalue.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem middleRadius_power (q n : ℕ) : middleRadius (q^n) = middleRadius q ^ n := by
  rw [middleRadius,middleRadius,inv_pow,Nat.cast_pow]
  apply congrArg Inv.inv
  apply (pow_left_inj₀ (by positivity) (by positivity) (show 2 ≠ 0 by decide)).mp
  rw [Real.sq_sqrt (by positivity),← pow_mul,mul_comm n,pow_mul,Real.sq_sqrt (by positivity)]

variable {A B M F V : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B] [Group M] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [IsTopologicalGroup M] [TotallyDisconnectedSpace M]
  [Group F] [Finite F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p q n r ℓ : ℕ} [Fact ℓ.Prime] [Fact p.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {j : B →* A} {s : M →* B} {f : A →* F} {ρ : Representation ℂ A V}
  {D : Set M} {t : M} {a : A} {l : ℂ}

theorem KernelInclusion.lower (h : KernelInclusion s (f.comp j)) (N : NormalInclusion j)
    (L : NormalInclusion (j.comp s)) (P : InvariantForm ρ)
    (z : adicCocycles κ.toRingHom (pull ρ j)) (c : PlaceContinuous κ.toRingHom ρ)
    (hp : ℓ ≠ p) (hq : 0 < q) (hn : 0 < n) (hr : 0 < r)
    (res : FiniteResidues ℓ D t) (wild : Primary p ((t^q)⁻¹ * L.action a t))
    (st : ∀ g ∈ D, L.action (a^n) g ∈ D)
    (triv : ∀ g ∈ insert t D, pull ρ j ((s g)^r) = 1 ∧ eval ((s g)^r) z = 0)
    (small : ∀ g, nearOne (matrixPlace V κ (pull ρ j (s g))) ∧
      nearOne (matrixPlace (V × ℂ) κ ((P.pullForm j).extension z (s g))) ∧
      (pull ρ j ((s g)^r) = 1 → pull ρ j (s g) = 1))
    (upper : WeightSource (q^n)
      ((L.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp L.continuous) (a^n))
      (vanishingClasses κ.toRingHom (pull ρ (j.comp s)) D))
    (ev : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) l (mkClass κ.toRingHom (pull ρ j) z)) :
    middleRadius q ≤ ‖l‖ := by
  let w := (CoefficientMap.restrict (pull ρ j) h.cont).cocycle κ.toRingHom z
  have e := h.restrict_eigen N L c n ev
  rw [CoefficientMap.first_class] at e
  have zero (g) (m : g ∈ insert t D) : pull ρ (j.comp s) g = 1 ∧ eval g w = 0 := by
    obtain ⟨u,v⟩ := triv g m
    have b := (small g).2.2 u
    rw [eval_pow_fixed z b] at v
    exact ⟨b,(smul_eq_zero.mp v).resolve_left (Nat.cast_ne_zero.mpr hr.ne')⟩
  have k := (P.pullForm (j.comp s)).extension_trivial w
    (zero t (Set.mem_insert _ _)).1 (zero t (Set.mem_insert _ _)).2
  have ce := (P.pullForm (j.comp s)).continuous_extension w (c.comp L.continuous)
  have scale := L.tame_eval hp wild ce k (fun g => (small g).2.1) n
  have u := L.residue_lower P w c (pow_pos hq n) res zero (fun g => (small g).1)
    (fun g => (small g).2.1) st (fun y _ => scale y) (fun _ _ m x => upper.bound m x) e
  rw [middleRadius_power,norm_pow] at u
  exact (pow_le_pow_iff_left₀ (middleRadius_pos hq).le (norm_nonneg _) hn.ne').mp u

end CatLib.Frobenius.External.Companion
