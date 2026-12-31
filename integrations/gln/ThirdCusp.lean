/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:57:54 +08:00
-/
import integrations.gln.MarkedCongruence
import CatLib.FusionCategory.Frobenius.Deformation.TracePowers
import Lean.Util.CollectAxioms

/-! # Frobenius at the third puncture

Apply the GLN hexagon in both cyclic orders. The two factors left by
the comparison of the first two inertia generators are conjugate to
the odd power on their product.
-/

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

open Deformation

theorem third_cusp {G : Type} [Group G] {φ : G → G → G} {μ : G → G}
    (a : IsAssociatorOperation φ μ) (x y : G) :
    ∃ b, lm μ x * ((φ x y)⁻¹ * lm μ y * φ x y) = b * lm μ (x*y) * b⁻¹ := by
  let z := (x*y)⁻¹
  have h := a.hex (x := x) (y := y) (w := z) (mul_inv_cancel _) (.one_left _) (.one_left _)
  rw [a.m1,mul_one,a.swap_eq_inv y z,a.swap_eq_inv z x] at h
  have k := a.hex (x := y) (y := x) (w := x⁻¹ * z * x)
    (show y * x * (x⁻¹ * z * x) = 1 by unfold z; group) (.one_left _) (.one_left _)
  have i := a.cf x⁻¹ z x
  have t := a.cf y y z
  rw [inv_inv,inv_mul_cancel,one_mul] at i
  rw [mul_inv_cancel_right,show y * z * y⁻¹ = x⁻¹ * z * x by unfold z; group] at t
  have c := a.cm x⁻¹ z
  rw [inv_inv] at c
  rw [a.m1,mul_one,a.swap_eq_inv x y,i,t,c] at k
  have e : x * (μ x * (φ x y)⁻¹ * μ y) * y = φ z x * μ (x*y) * (x*y) * φ y z := by
    rw [k,show μ z = (μ (x*y))⁻¹ from a.mi _]
    group
  rw [show μ z = (μ (x*y))⁻¹ from a.mi _,inv_inv] at h
  refine ⟨μ x * φ z x,?_⟩
  apply mul_right_cancel (b := μ x)
  calc
    _ = μ x * (x * (μ x * (φ x y)⁻¹ * μ y) * y) * (μ y * φ x y * μ x) := by
      unfold lm
      have u := (a.km (Commute.refl x)).eq
      have v := (a.km (Commute.refl y)).eq
      rw [mul_assoc (μ x) (μ x) x,← u,mul_assoc (μ y) (μ y) y,← v]
      group
    _ = _ := by
      rw [e,h]
      unfold lm
      have u := (a.km (Commute.refl (x*y))).eq
      rw [mul_assoc (μ (x*y)) (μ (x*y)) (x*y),← u]
      group

theorem raised_product (a : IsGrothendieckTeichmullerPair m f) :
    ∃ b, act m f (fx*fy) = b * GrothendieckTeichmullerTheory.lp (fx*fy) m * b⁻¹ := by
  rw [map_mul,act_x,act_y]
  obtain ⟨b,h⟩ := third_cusp (opP_holds m f ⟨a.der,a.two,a.three,a.bij⟩ F2) fx fy
  rw [show ph F2 f fx fy = f from ev_id f] at h
  exact ⟨b,h⟩

theorem Realized.line (r : Realized p m f) :
    Nonempty (ArithmeticLine p (act m f).toMonoidHom) := by
  obtain ⟨_,π,k,_,_,_,F,_,_,e,⟨x⟩⟩ := r
  exact ⟨⟨F,fun g => (e g).symm,LineAction.of_realization x⟩⟩

theorem cusp_powers (hp : p.Prime) (a : IsGrothendieckTeichmullerPair m f)
    (h : Braids.Exponent m p) (r : ArithmeticLine p (act m f).toMonoidHom) :
    CuspPowers (cuspMap p) r.F := by
  let u : F2 →ₜ* P p := ⟨proj p,primeToMap_continuous⟩
  have v (x : F2) (b : ∃ g, act m f x = g * GrothendieckTeichmullerTheory.lp x m * g⁻¹) :
      Raises r.F p (u x) := by
    obtain ⟨g,e⟩ := b
    have z : r.F (u x) = u (act m f x) := (r.intertwines x).symm
    exact ⟨u g,by rw [z,e,map_mul,map_mul,map_inv,lp_map,h.power hp (primeToGroup_away hp)]⟩
  refine ⟨p,hp.one_lt,v fx ⟨1,by rw [act_x,one_mul,inv_one,mul_one]⟩,
    v fy ⟨f⁻¹,by rw [act_y,inv_inv]⟩,?_⟩
  rw [map_mul]
  exact (congrArg (Raises r.F p) (map_mul u fx fy)).mp (v _ (raised_product a))

open Lean in
run_cmd do
  for name in [``third_cusp, ``raised_product, ``Realized.line,
      ``cusp_powers] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Tripod
