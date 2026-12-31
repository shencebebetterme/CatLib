/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:57:31 +08:00
-/
import integrations.gln.KummerKernels

/-! # Separating inertia at two distinct places by arbitrarily large factors

Use one function which is a unit at the first place but has nonzero order at the second. The order of this function times the inertia exponent on the cover is divisible by the Kummer degree.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

namespace Branch
open InertiaGroupOfValuation PuncturedLineFrobeniusOrbits
variable {m p : ℕ}

theorem size {c : K} (nc : c ≠ 0) (h : B.IsFunField ka K)
    (hp : p.Prime) [CharP K p] (cop : ¬ p ∣ m)
    {s : ClosureValuationSubring K} (ns : s ≠ ⊤)
    {t : K} (nt : t ≠ 0) (param : ∀ x : K, x ≠ 0 → ∃ z : ℤ,
      s.valuation (algebraMap K _ x) = s.valuation (algebraMap K _ t) ^ z)
    {z : ℤ} (e : s.valuation (algebraMap K _ c) = s.valuation (algebraMap K _ t) ^ z)
    (u : s.valuation (algebraMap K _ c) ≠ 1) {d : ℕ}
    (a : ∀ g ∈ InertiaGroupAt s, g^d ∈ kernel m c) : m ∣ z.natAbs * d := by
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  have pos : 0 < m := Nat.pos_of_ne_zero (fun b => cop (b ▸ dvd_zero _))
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (Cl K) c) pos
  have ny : y ≠ 0 := fun e => nc ((map_eq_zero_iff _ (algebraMap K (Cl K)).injective).mp
    (by rw [← hy,e,zero_pow pos.ne']))
  have unit := (natCast_ne_zero_and_valuation_eq_one_of_not_dvd p hp s m cop).2
  obtain ⟨x,nx,b⟩ := exists_valuation_eq_pow_of_inertia_fixes hp h s ns
    (pow_ne_zero d nc) m cop (y^d) (by rw [← pow_mul,mul_comm,pow_mul,hy,map_pow])
    (fun g hg => power_fixed hy ny hg unit (a _ (mem_inertiaGroupAt_iff.mpr hg)))
  obtain ⟨w,t'⟩ := param x nx
  let q := s.valuation (algebraMap K (Cl K) t)
  have nq : 0 < q := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr nt))
  have ne : q ≠ 1 := fun h => u (e.trans (by change q ^ _ = _; rw [h,one_zpow]))
  have eq : z * (d : ℤ) = w * (m : ℤ) := by
    apply (zpow_right_inj₀ nq ne).mp
    rw [zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
    rw [map_pow,map_pow,e,t'] at b
    exact b
  have f := congrArg Int.natAbs eq
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at f
  rw [f]
  exact dvd_mul_left _ _

theorem separate (h : B.IsFunField ka K) (hp : p.Prime) [CharP K p] {V W : P ka K}
    (ne : V ≠ W) {s : ClosureValuationSubring K} (e : below s = W.val) (b : ℕ) :
    ∃ U : OpenNormalSubgroup (GK K),
      (∀ v : ClosureValuationSubring K, below v = V.val → InertiaGroupAt v ≤ U.toSubgroup) ∧
      ∀ d : ℕ, 0 < d → (∀ g ∈ InertiaGroupAt s, g^d ∈ U) → b < d := by
  obtain ⟨c,nc,u,w⟩ := unit_separates h ne
  have ns : s ≠ ⊤ := fun a => W.2.2 (e.symm.trans (a ▸ below_top_eq_top))
  have z' := mt (unit_above e c).mpr w
  obtain ⟨t,nt,param⟩ := exists_uniformizer_valuation_zpow h s ns
  obtain ⟨z,eq⟩ := param c nc
  have nz : z ≠ 0 := fun r => z' (by rw [eq,r,zpow_zero])
  obtain ⟨m,le,pm⟩ := Nat.exists_infinite_primes (max p (z.natAbs*b) + 1)
  have cop : ¬ p ∣ m := fun v => by
    have := (Nat.prime_dvd_prime_iff_eq hp pm).mp v
    omega
  refine ⟨level pm.pos c,fun _ hv _ hg =>
    inertial_unit hp cop hv u (mem_inertiaGroupAt_iff.mp hg),?_⟩
  intro d hd a
  have mlt := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr nz) hd)
    (size nc h hp cop ns nt param eq z' a)
  exact lt_of_not_ge fun l => (show z.natAbs * b < m from by omega).not_ge
    (mlt.trans (Nat.mul_le_mul_left _ l))

end Branch

open Lean in
run_cmd do
  for name in [``Branch.size, ``Branch.separate] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
