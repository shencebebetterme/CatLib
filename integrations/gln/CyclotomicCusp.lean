/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:59:37 +08:00
-/
import integrations.gln.ThirdCusp

/-! # The cyclotomic exponent for an arithmetic lift of the marked line -/

noncomputable section
namespace CatLib.Frobenius.Gln.Tripod
open Function Set PadicSections PadicSections.GrothendieckTeichmullerTheory
open External.Companion External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

attribute [local instance] scalarTower algebraic galois

variable {π : Map} {j : Qb →+* ℂ} {p : ℕ}
  {m : ProfiniteInt₃} {f : F2} {σ : Qb ≃ₐ[ℚ] Qb}

open IsLocalRing Deformation
open PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem marked_exponent
    (h : ∀ N k : ℕ, ∀ z : Qb, 0 < N → z ^ N = 1 →
      (∃ w : ProfiniteInt₃, m = zi k * w ^ N) → σ z = z ^ (2 * k + 1))
    (u : ∀ N : ℕ, 0 < N → ¬p ∣ N → ∀ z : Qb, z^N = 1 → σ z = z^p) :
    Braids.Exponent m p := by
  intro N a b
  have : IsAlgClosed Qb := Rational.closed ℚ
  have : NeZero N := ⟨a.ne'⟩
  obtain ⟨z,t⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qb N
  obtain ⟨_,_,one,_,_,_,r,_,i,l,_,w,_⟩ := P1.p1_all.zh
  let n : ℕ+ := ⟨N,a⟩
  have e (v : ProfiniteInt₃) (j : ℕ) (s : r n v = j) : ∃ y, v = zi j * y ^ N := by
    have c : r n 1 = 0 := by simpa using (l n 1 1).1
    have d : r n ((zi j)⁻¹ * v) = 0 := by
      rw [(l _ _ _).1,s,← Int.cast_natCast (R := ZMod n) j,← i n,← (l n _ _).1,inv_mul_cancel,c]
    obtain ⟨y,g⟩ := (w _ _).mp d
    exact ⟨y,by rw [← show (zi j)⁻¹ * v = y ^ N from g,mul_inv_cancel_left]⟩
  let k := (r n m).val
  have v : r n m = k := (ZMod.natCast_zmod_val _).symm
  have y := (h N k z a t.pow_eq_one (e m k v)).symm.trans (u N a b z t.pow_eq_one)
  have q : 2*k+1 ≡ p [MOD N] := by
    apply t.pow_inj (Nat.mod_lt _ a) (Nat.mod_lt _ a)
    rw [t.eq_orderOf,pow_mod_orderOf,pow_mod_orderOf,y]
  have eq : r n (GrothendieckTeichmullerTheory.lp o m) = p := by
    change r n (zp (zi 1) m * zp (zi 1) m * zi 1) = p
    rw [one,(l _ _ _).1,(l _ _ _).1,v,i,← (ZMod.natCast_eq_natCast_iff _ _ _).mpr q]
    push_cast
    ring
  obtain ⟨g,d⟩ := e _ p eq
  have f : zi p = o ^ p := by
    have v : zp o (zi p) = zi p := one _
    rw [← v]
    exact (K.profinitePow_of o (Multiplicative.ofAdd (p : ℤ))).trans (zpow_natCast _ _)
  exact ⟨g,d.trans (congrArg (fun x => x * g^N) f)⟩

theorem lift_at_roots [Fact p.Prime] (j : Qb →+* ℂ) :
    ∃ (V : ValuationSubring Qb) (σ : Gal(Qb/ℚ)), Cofinal V ∧ CharP (ResidueField V) p ∧
      AtCusp V p σ.toRingEquiv ∧
      ∀ N : ℕ, 0 < N → ¬p ∣ N → ∀ z : Qb, z^N = 1 → σ z = z^p := by
  obtain ⟨ι⟩ := completed_place p
  obtain ⟨τ,i,h,w⟩ := Braids.isometric_frobenius ι
  let f := ι.toRingHom.comp j
  obtain ⟨σ,e⟩ := LocalPlace.restrict j τ
  refine ⟨_,σ,LocalPlace.cofinal f,LocalPlace.char f,⟨fun v => ?_,fun v a => ?_⟩,?_⟩
  · change ‖ι (j (σ v))‖ ≤ (1 : ℝ) ↔ ‖ι (j v)‖ ≤ (1 : ℝ)
    rw [e,i]
  · rw [← (LocalPlace.normVal f).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]
    change ‖ι (j (σ v - v^p))‖ < (1 : ℝ)
    rw [map_sub j,map_pow j,e]
    exact h _ a
  intro N a b z l
  apply j.injective
  rw [e,map_pow]
  exact w _ a b _ (by rw [← map_pow,l,map_one])

theorem arithmetic_power (hp : p.Prime) (h : Mark j π) (V : ValuationSubring Qb)
    (cof : Cofinal V) [CharP (ResidueField V) p] (z : AtCusp V p σ.toRingEquiv)
    (root : ∀ N : ℕ, 0 < N → ¬p ∣ N → ∀ z : Qb, z^N = 1 → σ z = z^p)
    (n : ℕ) (pos : 0 < n) (a : IsGrothendieckTeichmullerPair m f)
    (u : Ind π (σ^n) (act m f)) :
    (∃ r : ArithmeticLine p (act m f).toMonoidHom, CuspPowers (cuspMap p) r.F) ∧
    ∀ k : ℕ, 0 < k → ∃ m' f', Realized p m' f' ∧ ∀ g, act m' f' g = (act m f)^[k] g := by
  obtain ⟨s,b,l,_,mul,chi⟩ := (iso j).2 π h
  have pair (τ) : IsGrothendieckTeichmullerPair (s τ).1 (s τ).2 := b.mapsTo (mem_univ _)
  have eq : s (σ^n) = (m,f) := (((main' j).2 π h).1 (σ^n)).unique
    ⟨pair _,l _⟩ ⟨a,u⟩
  have one : s 1 = (1,1) := (((main' j).2 π h).1 1).unique
    ⟨pair _,l _⟩ ⟨trivial_pair,trivial_ind π⟩
  have iterate (τ : Gal(Qb/ℚ)) (k : ℕ) (g : F2) :
      act (s (τ^k)).1 (s (τ^k)).2 g = (act (s τ).1 (s τ).2)^[k] g := by
    induction k with
    | zero => rw [pow_zero,one]; exact trivial_action g
    | succ k ih =>
      rw [pow_succ',mul,Function.iterate_succ_apply']
      exact congrArg (act _ _) ih
  constructor
  · have start : Realized p (s σ).1 (s σ).2 :=
      of_lift hp h (pair _) V cof z 1 (by decide) (by rw [pow_one]; exact l _)
    obtain ⟨A⟩ := start.line
    have c := cusp_powers hp (pair σ) (marked_exponent (chi σ) root) A
    obtain ⟨r⟩ := (of_lift hp h a V cof z n pos u).line
    have t : r.F = Pencil.power A.F n := by
      ext g
      obtain ⟨x,rfl⟩ := primeToMap_surjective g
      have i : Semiconj (proj p) (act (s σ).1 (s σ).2) A.F := A.intertwines
      have v := iterate σ n x
      rw [eq] at v
      exact (r.intertwines x).symm.trans ((congrArg (proj p) v).trans
        ((i.iterate_right n x).trans (Pencil.power_iterate _ _ _).symm))
    exact ⟨r,t.symm ▸ c.iterate pos⟩
  intro k hk
  refine ⟨_,_,of_lift hp h (pair _) V cof z (n*k) (Nat.mul_pos pos hk) (l _),fun g => ?_⟩
  rw [pow_mul,iterate,eq]

theorem near_cusps (hp : p.Prime) {U : Set F2} (o : IsOpen U) (u : 1 ∈ U) (M : ℕ)
    (pos : 0 < M) :
    ∃ m f, IsGrothendieckTeichmullerPair m f ∧ (∃ b, m = b^M) ∧ f ∈ U ∧ Realized p m f ∧
      (∃ r : ArithmeticLine p (act m f).toMonoidHom, CuspPowers (cuspMap p) r.F) ∧
      ∀ k : ℕ, 0 < k → ∃ m' f', Realized p m' f' ∧ ∀ g, act m' f' g = (act m f)^[k] g := by
  have : Fact p.Prime := ⟨hp⟩
  let j : Qb →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom
  obtain ⟨π,h⟩ := (iso j).1
  obtain ⟨V,σ,c,b,z,root⟩ := lift_at_roots (p := p) j
  obtain ⟨n,m,f,pn,a,i,w,d⟩ := small_power h σ o u M pos
  exact ⟨m,f,a,w,d,of_lift hp h a V c z n pn i,arithmetic_power hp h V c z root n pn a i⟩

open Lean in
run_cmd do
  for name in [``marked_exponent, ``lift_at_roots, ``arithmetic_power,
      ``near_cusps] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Tripod
