/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:56:48 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ConjugationAction
public import CatLib.HopfAlgebra.Quantum.TwistedDoubleR
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Right representations of the double give central graded spaces

For a right representation V of D^ω(G), let V_g = V E(g,1). Right
multiplication by U_x transports V_g to V_{x⁻¹gx}. The DPR product law
gives its multiplier θ_g(x,y), hence a half-braiding in Vec_G^ω.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open CategoryTheory GradedVec MulOpposite
open scoped Classical BigOperators
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
  {V : Type u} [AddCommGroup V] [Module k V]
local notation "D" => TwistedDouble.Algebra h n
local notation "E" => basis h n
local notation "P" => (fun g : G => E (g,1))

/-- A right action of the k-algebra D is a k-algebra map D → End_k(V)ᵒᵖ. -/
abbrev RightRepresentation (V : Type u) [AddCommGroup V] [Module k V] :=
  D →ₐ[k] (Module.End k V)ᵐᵒᵖ

variable {h n} (ρ : RightRepresentation h n V)
local notation "A" => (fun d : D => MulOpposite.unop (ρ d))

private theorem act_mul (d e : D) (v : V) : A e (A d v) = A (d*e) v := by
  simp only [map_mul,unop_mul,Module.End.mul_apply]

/-- The flux-g subspace consists of v such that v E(g,1) = v. -/
def flux (g : G) : Submodule k V := LinearMap.eqLocus (A (P g)) LinearMap.id

/-- The complete orthogonal projections decompose each vector v = ∑_g v E(g,1). -/
theorem sum_flux (v : V) : ∑ g : G, A (P g) v = v := by
  have eq := congrArg (fun d : D => A d v) (sum_basis_one h n)
  simpa only [map_sum,Finset.unop_sum,LinearMap.sum_apply,map_one,unop_one,Module.End.one_apply] using eq

/-- Translation by the unit U_x acts on the whole representation by an invertible linear map. -/
def shift (x : G) : V ≃ₗ[k] V := LinearEquiv.ofLinearMap
  (A (translation h n x).val) (A ((translation h n x)⁻¹).val)
  (by ext v; change A (translation h n x).val (A ((translation h n x)⁻¹).val v) = v
      rw [act_mul]
      simp)
  (by ext v; change A ((translation h n x)⁻¹).val (A (translation h n x).val v) = v
      rw [act_mul]
      simp)

private theorem left_support (a x : G) : P a * (translation h n x).val = E (a,x) := by
  simp only [basis_mul_translation,one_mul,(thetaCocycle h n).left_unit,Units.val_one,one_smul]

private theorem right_support {a b : G} (x : G) (p : a*x = x*b) :
    (translation h n x).val * P b = E (a,x) := by
  have e : MulAut.conj x b = a := mul_right_cancel ((ConjugationAction.source_eq x b).trans p.symm)
  simp only [translation_mul_basis,e,mul_one,(thetaCocycle h n).right_unit,Units.val_one,one_smul]

/-- Translation by x restricts to a linear isomorphism V_a ≃ V_b whenever ax = xb. -/
def fluxTransport {a b : G} (x : G) (p : a*x = x*b) : flux ρ a ≃ₗ[k] flux ρ b :=
  (shift ρ x).ofSubmodules _ _ (by
    ext w
    obtain ⟨v,rfl⟩ := (shift ρ x).surjective w
    have equiv : A (P b) (shift ρ x v) = shift ρ x (A (P a) v) := by
      change A (P b) (A (translation h n x).val v) = A (translation h n x).val (A (P a) v)
      rw [act_mul, act_mul, left_support, right_support x p]
    simp only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    change (A (P a) v = v) ↔ A (P b) (shift ρ x v) = shift ρ x v
    rw [equiv,(shift ρ x).injective.eq_iff])

/-- On V_a, U_x acts by the single arrow E(a,x). -/
theorem fluxTransport_apply {a b : G} (x : G) (p : a*x = x*b) (v : flux ρ a) :
    (fluxTransport ρ x p v : V) = A (E (a,x)) v := by
  change A (translation h n x).val v = _
  rw [← left_support (h := h) (n := n) a x, ← act_mul]
  exact congrArg (A (translation h n x).val) v.property.symm

/-- The graded diagram attached to the right representation has component V_a at a. -/
def fluxDiagram : Discrete G ⥤ ModuleCat.{u} k := Discrete.functor (fun a => ModuleCat.of k (flux ρ a))

/-- Multiplying successive homogeneous vectors by E(a,x) and E(aˣ,y) gives
θ_a(x,y) times their transport by E(a,xy). -/
def fluxAction : ConjugationAction ω (fluxDiagram ρ) where
  transport := fluxTransport ρ
  comp := by
    intro a b c x y p q v
    change flux ρ a at v
    apply Subtype.ext
    have e : rightConjugation x a = b := mul_left_cancel ((ConjugationAction.target_eq a x).symm.trans p)
    change ((fluxTransport ρ y q (fluxTransport ρ x p v)) : V) =
      ((doubleTheta ω a x y : kˣ) : k) • ((fluxTransport ρ (x*y) _ v) : V)
    rw [fluxTransport_apply ρ y q _, fluxTransport_apply ρ x p v, fluxTransport_apply ρ (x*y) _ v,
      act_mul]
    simp only [basis_mul,e,ite_true,
      map_smul,unop_smul,LinearMap.smul_apply]

/-- A finite-dimensional right representation defines a central object by its
flux decomposition and the half-braiding v_a ⊗ w_x ↦ w_x ⊗ v_a E(a,x). -/
def representationCenter [FiniteDimensional k V] : Center (TwistedGradedVec ω h) :=
  let X : TwistedGradedVec ω h := ⟨fluxDiagram ρ, Set.toFinite _, fun a =>
    inferInstanceAs (Module.Finite k (flux ρ a))⟩
  ConjugationAction.centerObject (X := X) h (fluxAction ρ)

end CatLib.TwistedDouble
