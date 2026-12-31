/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:15:56 +08:00
-/
import integrations.gln.SmallTeichmuller
import CatLib.FusionCategory.Frobenius.MarkedConstantField
import Lean.Util.CollectAxioms

/-! # Teichmüller pairs arbitrarily close to the identity on the special fiber -/

noncomputable section
namespace CatLib.Frobenius.Gln.Tripod
open Function Set PadicSections PadicSections.GrothendieckTeichmullerTheory
open External.Companion External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

attribute [local instance] scalarTower algebraic galois

variable {π : Map} {j : Qb →+* ℂ} {p : ℕ}
  {m : ProfiniteInt₃} {f r : F2} {t : RatFuncClosure₂}
  {σ : Qb ≃ₐ[ℚ] Qb} {α : RingAut RatFuncClosure₂}


open IsLocalRing

def Realized (p : ℕ) (m : ProfiniteInt₃) (f : F2) : Prop :=
  ∃ (j : Qb →+* ℂ) (π : Map) (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p)
    (F : P p →* P p), Mark j π ∧ Continuous F ∧
    (∀ g, F (proj p g) = proj p (act m f g)) ∧
    Nonempty (Realization (map π p) (Rational.const k) (Rational.coord k)
      (Nat.card k) F (proj p f))

theorem of_lift (hp : p.Prime) (h : Mark j π) (a : IsGrothendieckTeichmullerPair m f)
    (V : ValuationSubring Qb) (cof : Cofinal V) [CharP (ResidueField V) p]
    (z : AtCusp V p σ.toRingEquiv) (n : ℕ) (pos : 0 < n)
    (i : Ind π (σ^n) (act m f)) : Realized p m f := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsAlgClosed Qb := Rational.closed ℚ
  have : IsAlgClosed (ResidueField V) := ValuedDescent.closed_residue V
  let k := GaloisField p n
  have cardinal : Nat.card k = p ^ n := GaloisField.card p n pos.ne'
  have : IsAlgClosed (Rational.const k) := Rational.closed k
  have := Rational.algebraic k
  obtain ⟨e⟩ := Rational.special_residue (p := p) V k
  have ar : AtCusp V (Nat.card k) (σ^n).toRingEquiv := by
    rw [cardinal,Rational.restrict_pow]
    exact z.pow n
  have pow (d : Rational.const k) :
      iterateFrobeniusEquiv (Rational.const k) p n d = d ^ Nat.card k := by rw [cardinal]; rfl
  obtain ⟨F,u,r,w⟩ := realize hp h a i cof e ar Nat.card_pos (Rational.tr k) pow
  exact ⟨j,π,k,inferInstance,inferInstance,inferInstance,F,h,u,r,w⟩

/-- A prescribed finite torsion order can be fixed at the same time as
an arbitrary open condition at the identity in the free profinite group. -/
theorem near_powers (hp : p.Prime) {U : Set F2} (o : IsOpen U) (u : 1 ∈ U) (M : ℕ)
    (pos : 0 < M) :
    ∃ m f, IsGrothendieckTeichmullerPair m f ∧ (∃ b, m = b^M) ∧ f ∈ U ∧ Realized p m f ∧
      ∀ k : ℕ, 0 < k → ∃ m' f', Realized p m' f' ∧ ∀ g, act m' f' g = (act m f)^[k] g := by
  have : Fact p.Prime := ⟨hp⟩
  let j : Qb →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom
  obtain ⟨π,h⟩ := (iso j).1
  obtain ⟨ι⟩ := completed_place p
  obtain ⟨τ,r,l,_⟩ := Braids.isometric_frobenius ι
  obtain ⟨V,σ,c,b,z⟩ := LocalPlace.frobenius j ι τ r l
  obtain ⟨n,m,f,pn,a,i,w,d⟩ := small_power h σ o u M pos
  refine ⟨m,f,a,w,d,of_lift hp h a V c z n pn i,?_⟩
  obtain ⟨s,b,l,_,mul,_⟩ := (iso j).2 π h
  have pair (τ) : IsGrothendieckTeichmullerPair (s τ).1 (s τ).2 :=
    b.mapsTo (mem_univ _)
  have eq : s (σ^n) = (m,f) := (((main' j).2 π h).1 (σ^n)).unique
    ⟨pair _,l _⟩ ⟨a,i⟩
  have one : s 1 = (1,1) := (((main' j).2 π h).1 1).unique
    ⟨pair _,l _⟩ ⟨trivial_pair,trivial_ind π⟩
  intro k hk
  refine ⟨_,_,of_lift hp h (pair _) V c z (n*k) (Nat.mul_pos pn hk) (l _),?_⟩
  intro g
  rw [pow_mul]
  clear hk
  induction k with
  | zero => rw [pow_zero,one]; exact trivial_action g
  | succ k ih =>
    rw [pow_succ',mul,eq,Function.iterate_succ_apply']
    exact congrArg (act m f) ih

/-- A prescribed finite torsion order can be fixed at the same time as
an arbitrary open condition at the identity in the free profinite group. -/
theorem near (hp : p.Prime) {U : Set F2} (o : IsOpen U) (u : 1 ∈ U) (M : ℕ)
    (pos : 0 < M) :
    ∃ m f, IsGrothendieckTeichmullerPair m f ∧ (∃ b, m = b^M) ∧ f ∈ U ∧ Realized p m f := by
  obtain ⟨m,f,a,w,d,b,_⟩ := near_powers hp o u M pos
  exact ⟨m,f,a,w,d,b⟩

open Lean in
run_cmd do
  for name in [``small_power, ``fixes_torsion, ``of_lift,
      ``near_powers, ``near] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Tripod
