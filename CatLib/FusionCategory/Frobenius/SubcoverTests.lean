/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:28:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InertiaOnSubcovers
public import CatLib.FusionCategory.Frobenius.MixedPurity

/-! # Restricting valuation tests and integral points to a subcover -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open Arrangement MvPolynomial
variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {b : MvPolynomial J V} {D : Subring N} {x : N}

open IsLocalRing

variable {Q : Type} [Group Q] {d : G →* Q}

namespace Subcover
variable (C : Subcover k ρ d)

variable {v : J → C.L} (eq : ∀ i, C.i (v i) = z i)
include eq

theorem eval (a : MvPolynomial J k) : C.i (aeval v a) = aeval z a := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [aeval_C,aeval_C]; rfl
  | add a b h t => rw [map_add,map_add,h,t,map_add]
  | mul_X a i h => rw [map_mul,map_mul,h,aeval_X,eq,map_mul,aeval_X]

theorem independent (ind : AlgebraicIndependent k z) : AlgebraicIndependent k v :=
  AlgebraicIndependent.of_comp C.L.val (show AlgebraicIndependent k (C.L.val ∘ v) by
    rw [show C.L.val ∘ v = z from funext eq]; exact ind)

theorem gauss (g : Gauss V W z) : Gauss V (W.comap C.i) v := by
  have e (a) : C.i (atVars V v a) = atVars V z a := by
    rw [← evaluate_map,← evaluate_map,C.eval eq]
  exact ⟨fun a => show C.i (atVars V v a) ∈ W by rw [e]; exact g.integral _,
    fun a => by rw [small_preimage,e,g.small]⟩

theorem divisor {q : MvPolynomial J k} (m : Divisor z q W) :
    Divisor v q (W.comap C.i) :=
  ⟨m.prime,fun a => show C.i (aeval v a) ∈ W by rw [C.eval eq]; exact m.mem _,
    fun a => by rw [small_preimage,C.eval eq,m.small]⟩

omit eq in
theorem inert [Finite G] [Infinite k] [Infinite (ResidueField V)] {D' : Subring C.L}
    (s : Distinct ρ W) (T : Tests V v C.τ D' b (W.comap C.i))
    (e : ∀ a ∈ D', C.i a ∈ D) (closed : integralRing D ≤ D)
    {E : Type} [Field E] (ψ : D →+* E) (g : G)
    (h : ∀ a b : D, ρ g a.val = b.val → ψ a = ψ b) : d g = 1 := by
  let u := (C.i.comp D'.subtype).codRestrict D fun x => e x x.2
  have sub (x : integralRing D') : C.i x.val ∈ D := by
    apply closed
    exact RingHom.IsIntegralElem.of_comp (f := u) (g := D.subtype)
      ((show D'.subtype.IsIntegralElem x.val from x.2).map C.i)
  let t := (C.i.comp (integralRing D').subtype).codRestrict D sub
  apply (C.ker s g).mp
  apply T.free E (ψ.comp t) (C.π g)
  intro a b i
  exact h (t a) (t b) ((C.action g _).symm.trans (congrArg C.i i))

end Subcover

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
