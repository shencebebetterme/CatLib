/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:44:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Cohomology.Principal
public import CatLib.HopfAlgebra.Taft.Integrals

/-! # Finite cohomology of Taft algebras

We construct a two-step resolution directly from the augmented algebra
presentation. The two middle modules are eigenspaces for right multiplication
by the grouplike generator. The nilpotent generator maps the second onto the
augmentation kernel of the first, with kernel the left integral line.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfCohomology
open CategoryTheory
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {n : ℕ} {q : k}

namespace Period
/-- The fixed space under right multiplication, as a left module. -/
def fixed (g : H) : Submodule H H where
  carrier := {x | x*g = x}
  zero_mem' := zero_mul _
  add_mem' := fun {x y} hx hy => by
    change x*g = x at hx
    change y*g = y at hy
    change (x+y)*g = x+y
    rw [add_mul, hx, hy]
  smul_mem' := fun x y hy => by
    change y*g = y at hy
    change x*y*g = x*y
    rw [mul_assoc, hy]

theorem norm_fixed {g : H} (h : g^n = 1) : (∑ i ∈ Finset.range n, g^i) ∈ fixed g := by
  have e := geom_sum_mul g n
  rw [h, sub_self, mul_sub, mul_one, sub_eq_zero] at e
  exact e

theorem mul_norm {g y : H} (h : y ∈ fixed g) :
    y * (∑ i ∈ Finset.range n, g^i) = (n : k) • y := by
  have pow (i : ℕ) : y * g^i = y := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← mul_assoc, ih]; exact h
  simp [Finset.mul_sum, pow, Nat.cast_smul_eq_nsmul]

theorem projective_fixed {g : H} (h : g^n = 1) (hn : (n : k) ≠ 0) :
    Module.Projective H (fixed g) := by
  let a := ∑ i ∈ Finset.range n, g^i
  let r : H →ₗ[H] fixed g := (LinearMap.mulRight H ((n : k)⁻¹ • a)).codRestrict _ fun x => by
    change x * ((n : k)⁻¹ • a) * g = x * ((n : k)⁻¹ • a)
    rw [mul_assoc, smul_mul_assoc, show a*g = a from norm_fixed h]
  apply Module.Projective.of_split (fixed g).subtype r
  ext x
  change x.val * ((n : k)⁻¹ • a) = x.val
  rw [mul_smul_comm, show x.val * a = (n : k) • x.val from mul_norm x.property,
    inv_smul_smul₀ hn]

/-- A right eigenspace of the regular representation is at most one-dimensional
when the eigenvalue is specified on all elements of the algebra. -/
theorem proportional (k : Type u) [Field k] [HopfAlgebra k H] [FiniteDimensional k H]
    {u t : H} (nt : t ≠ 0) (h : ∀ a, ∃ c : k, u*a = c • u ∧ t*a = c • t) :
    ∃ c : k, u = c • t := by
  obtain ⟨φ,nφ,hφ⟩ := Hopf.exists_rightIntegralOn_ne_zero (k := k) (H := H)
  have detect (x : H) (z : ∀ y, φ (x*y) = 0) : x = 0 := by
    obtain ⟨x,rfl⟩ := (Hopf.antipode_bijective k H).surjective x
    have : x = 0 := by
      apply Hopf.dualAct_apply_injective nφ hφ
      ext y
      rw [Hopf.dualAct_apply, z, Hopf.dualAct_apply, map_zero, zero_mul, map_zero]
    rw [this, map_zero]
  have ne : φ t ≠ 0 := fun e => nt (detect _ fun y => by
    obtain ⟨c,_,hc⟩ := h y
    rw [hc, map_smul, e, smul_zero])
  refine ⟨φ u / φ t, sub_eq_zero.mp (detect _ fun y => ?_)⟩
  obtain ⟨c,hc,hd⟩ := h y
  rw [sub_mul, smul_mul_assoc, hc, hd, map_sub, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm, div_mul_cancel₀ _ ne, sub_self]

end Period

open Period
variable (T : TaftGenerators (Bialgebra.counitAlgHom k H) n q)
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "G" => (q⁻¹ • T.g)

private theorem order_twisted : G ^ n = 1 := by
  rw [smul_pow, inv_pow, T.primitive.pow_eq_one, T.pow_g, inv_one, one_smul]

private theorem twist : G * T.x = T.x * T.g := by
  have nq := T.primitive.ne_zero (by have := T.two_le; omega)
  rw [smul_mul_assoc, T.comm, inv_smul_smul₀ nq]

private theorem integral_fixed : T.leftIntegral ∈ fixed G := by
  have hn := T.two_le
  have e : T.g * T.x ^ (n-1) = q ^ (n-1) • (T.x ^ (n-1) * T.g) := by
    simpa only [pow_one] using T.pow_g_mul_pow_x 1 (n-1)
  have es : q⁻¹ = q ^ (n-1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel (by omega), T.primitive.pow_eq_one]
  change T.leftIntegral * G = T.leftIntegral
  rw [TaftGenerators.leftIntegral, mul_smul_comm, es, mul_assoc, ← mul_smul_comm, ← e,
    ← mul_assoc, T.norm_mul_g]

private theorem integral_mul_x : T.leftIntegral * T.x = 0 := by
  have := T.two_le
  rw [TaftGenerators.leftIntegral, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega),
    T.pow_x, mul_zero]

private theorem proportional_integral [FiniteDimensional k H]
    {u : H} (hu : u ∈ fixed G) (hx : u*T.x = 0) :
    ∃ c : k, u = c • T.leftIntegral := by
  have inv (y : H) (h : y ∈ fixed G) : y * T.g = q • y := by
    have nq := T.primitive.ne_zero (by have := T.two_le; omega)
    change y * G = y at h
    rw [mul_smul_comm] at h
    exact (smul_inv_smul₀ nq _).symm.trans (congrArg (q • ·) h)
  apply proportional k T.leftIntegral_ne_zero
  intro a
  have ha : a ∈ Algebra.adjoin k {T.g,T.x} := by rw [T.generate]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · exact ⟨q, inv _ hu, inv _ (integral_fixed T)⟩
    · obtain rfl : a = T.x := ha
      exact ⟨0, by rw [hx, zero_smul], by rw [integral_mul_x, zero_smul]⟩
  | algebraMap r =>
    exact ⟨r, by rw [← Algebra.commutes, ← Algebra.smul_def],
      by rw [← Algebra.commutes, ← Algebra.smul_def]⟩
  | add a b _ _ ha hb =>
    obtain ⟨r,hr,hr'⟩ := ha
    obtain ⟨s,hs,hs'⟩ := hb
    exact ⟨r+s, by rw [mul_add,hr,hs,add_smul], by rw [mul_add,hr',hs',add_smul]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨r,hr,hr'⟩ := ha
    obtain ⟨s,hs,hs'⟩ := hb
    exact ⟨r*s, by rw [← mul_assoc,hr,smul_mul_assoc,hs,smul_smul],
      by rw [← mul_assoc,hr',smul_mul_assoc,hs',smul_smul]⟩

private theorem norm_image (z : H) :
    ∃ y ∈ fixed G, z*T.norm = ε z • T.norm + y*T.x := by
  have hz : z ∈ Submodule.span k (Set.range T.monomial) := by rw [T.span_monomial]; trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hz
    have pow (m : ℕ) : T.g^m * T.norm = T.norm := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ',mul_assoc,ih,T.g_mul_norm]
    rw [TaftGenerators.monomial, mul_assoc, pow, map_mul, map_pow, map_pow,
      T.counit_x, T.counit_g, one_pow, mul_one]
    cases i.val with
    | zero => exact ⟨0, (fixed G).zero_mem, by simp⟩
    | succ r =>
      let N := ∑ i ∈ Finset.range n, G ^ i
      refine ⟨T.x ^ r * N, (fixed G).smul_mem _ (norm_fixed (order_twisted T)), ?_⟩
      have ex (m : ℕ) : G ^ m * T.x = T.x * T.g ^ m := by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, mul_assoc, twist, ← mul_assoc, ih, mul_assoc, pow_succ]
      have ee : N*T.x = T.x*T.norm := by
        simp only [N,TaftGenerators.norm,Finset.sum_mul,Finset.mul_sum,ex]
      rw [zero_pow (Nat.succ_ne_zero _),zero_smul,zero_add,mul_assoc,ee,← mul_assoc,pow_succ]
  | zero => exact ⟨0, (fixed G).zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,hu,eu⟩ := ha
    obtain ⟨v,hv,ev⟩ := hb
    exact ⟨u+v,(fixed G).add_mem hu hv, by rw [add_mul,eu,ev,map_add,add_smul,add_mul]; abel⟩
  | smul c z _ h =>
    obtain ⟨u,hu,eu⟩ := h
    exact ⟨c • u, (fixed G).smul_of_tower_mem c hu, by
      rw [smul_mul_assoc, eu, map_smul, smul_add, smul_mul_assoc, smul_eq_mul, smul_smul]⟩

include T in
/-- Finite generation for Taft Hopf algebras, in every rank and in any
characteristic admitting the required primitive root. -/
theorem HasTensorPeriods.of_taft : HasTensorPeriods k H := by
  have hn := T.two_le
  let : NeZero n := ⟨by omega⟩
  have nz : (n : k) ≠ 0 := T.primitive.neZero'.out
  let : FiniteDimensional k H := Module.finite_of_finrank_pos (T.dim.symm ▸
    (show 0 < n^2 by positivity))
  let P := fixed T.g
  let Q := fixed G
  let : IsNoetherianRing H := IsNoetherianRing.of_finite k H
  let : Module.Projective H P := projective_fixed T.pow_g nz
  let : Module.Projective H Q := projective_fixed (order_twisted T) nz
  let p := (augmentation k H).comp P.subtype
  let d := (LinearMap.mulRight H T.x ∘ₗ Q.subtype).codRestrict P fun y => by
    change y.val * T.x * T.g = y.val * T.x
    rw [mul_assoc, ← twist T, ← mul_assoc, show y.val*G = y.val from y.property]
  let val (x : trivial k H) : k := x
  let j : trivial k H →ₗ[H] Q := {
    toFun := fun c => ⟨val c • T.leftIntegral, Q.smul_of_tower_mem _ (integral_fixed T)⟩
    map_add' := fun b c => Subtype.ext (add_smul (val b) (val c) T.leftIntegral)
    map_smul' := fun x c => Subtype.ext (by
      change (ε x * val c) • T.leftIntegral = x * (val c • T.leftIntegral)
      rw [mul_smul_comm, T.leftIntegral_mem, ← mul_smul, mul_comm]) }
  have sur : Function.Surjective p := by
    intro c
    refine ⟨⟨(val c / n) • T.norm,P.smul_of_tower_mem _ T.norm_mul_g⟩,?_⟩
    change ε ((val c / n) • T.norm) = val c
    simp [TaftGenerators.norm, show Coalgebra.counit (R := k) T.g = 1 from T.counit_g,
      div_mul_cancel₀ _ nz]
  have hp : Function.Exact d p := by
    intro y
    constructor
    · intro hy
      obtain ⟨z,hz,eq⟩ := norm_image T y.val
      rw [show ε y.val = 0 from hy, zero_smul, zero_add,
        show y.val * T.norm = (n : k) • y.val from mul_norm y.property] at eq
      refine ⟨⟨(n : k)⁻¹ • z, Q.smul_of_tower_mem _ hz⟩, Subtype.ext ?_⟩
      change ((n : k)⁻¹ • z) * T.x = y.val
      rw [smul_mul_assoc, ← eq, inv_smul_smul₀ nz]
    · rintro ⟨z,rfl⟩
      change ε (z.val * T.x) = 0
      rw [map_mul,T.counit_x,mul_zero]
  have hd : Function.Exact j d := by
    intro y
    constructor
    · intro hy
      obtain ⟨c,hc⟩ := proportional_integral T y.property (congrArg Subtype.val hy)
      exact ⟨c,Subtype.ext hc.symm⟩
    · rintro ⟨c,rfl⟩
      apply Subtype.ext
      change (val c • T.leftIntegral) * T.x = 0
      rw [smul_mul_assoc, integral_mul_x, smul_zero]
  have hj : Function.Injective j := fun b c h =>
    smul_left_injective k T.leftIntegral_ne_zero
      (show val b • T.leftIntegral = val c • T.leftIntegral from congrArg Subtype.val h)
  obtain ⟨s, ps, qs, fin⟩ := exists_period_of_pair k H
    (P := ModuleCat.of H P) (Q := ModuleCat.of H Q) p d j sur hp hd hj
  exact HasTensorPeriods.of_periodic s

include T in
theorem of_taft : FiniteGeneration k H :=
  (HasTensorPeriods.of_taft T).finiteGeneration

end CatLib.HopfCohomology
