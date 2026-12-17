/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:09:22 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleRepresentation
public import Mathlib.LinearAlgebra.Pi

/-! # Projective conjugation actions give right DPR modules

For finite G, the direct sum of the fibres is the finite product ∏_a V_a.
The operator E(a,x) reads the a-coordinate, applies r_x, and writes the
result into the single coordinate x⁻¹ax.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.ConjugationAction
open CategoryTheory TwistedDouble MulOpposite
open scoped Classical BigOperators
universe u
variable {G k : Type u} [Group G] [Fintype G] [Field k] {ω : G → G → G → kˣ}
  {V : Discrete G ⥤ ModuleCat.{u} k} (r : ConjugationAction ω V)
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
set_option quotPrecheck false in
local notation "F" => (fun a : G => (V.obj ⟨a⟩ : Type _))
set_option quotPrecheck false in
local notation "M" => (∀ a : G, F a)

omit [Fintype G] in
include n in
/-- Normalization of θ implies r_1 = id in every projective conjugation action. -/
theorem transport_one (a : G) (v : V.obj ⟨a⟩) : r.transport 1 (mul_one a |>.trans (one_mul a).symm) v = v := by
  let p : a*1=1*a := by simp
  apply (r.transport 1 p).injective
  have eq := r.comp 1 1 p p v
  simpa [doubleTheta, n.middle, n.left] using eq

/-- On the total vector space, the right arrow operator is ι_{aˣ} r_x π_a. -/
def arrow (i : G × G) : Module.End k M :=
  (LinearMap.single k F (rightConjugation i.2 i.1)) ∘ₗ
    (r.transport i.2 (target_eq i.1 i.2)).toLinearMap ∘ₗ LinearMap.proj i.1

omit [Fintype G] in
/-- The coordinate formula for the action of E(a,x) may use any b with ax = xb. -/
theorem arrow_apply {a b : G} (x : G) (p : a*x=x*b) (v : M) :
    r.arrow (a,x) v = Pi.single b (r.transport x p (v a)) := by
  obtain rfl : b = rightConjugation x a := mul_left_cancel (p.symm.trans (target_eq a x))
  rfl

include n in
/-- Summing the operators E(a,1) recovers the identity on ∏_a V_a. -/
theorem arrow_one : ∑ a : G, op (r.arrow (a,1)) = 1 := by
  apply unop_injective
  apply LinearMap.ext
  intro v
  simp only [Finset.unop_sum,unop_op,LinearMap.sum_apply,unop_one,Module.End.one_apply]
  have f (a : G) : r.arrow (a,1) v = Pi.single a (v a) := by
    rw [arrow_apply r 1 (show a*1=1*a by simp),transport_one r n]
  simpa only [f] using (Finset.univ_sum_single v)

omit [Fintype G] in
/-- The arrow operators satisfy the DPR product table as operators for a right action. -/
theorem arrow_mul (i j : G × G) :
    op (r.arrow i) * op (r.arrow j) = if action G i.2⁻¹ i.1 = j.1 then
      ((doubleTheta ω i.1 i.2 j.2 : kˣ) : k) • op (r.arrow (i.1,i.2*j.2)) else 0 := by
  obtain ⟨a,x⟩ := i
  obtain ⟨b,y⟩ := j
  change _ = if rightConjugation x a = b then _ else _
  by_cases e : rightConjugation x a = b
  · have p : a*x=x*b := (target_eq a x).trans (congrArg (x*·) e)
    let c := rightConjugation y b
    have q : b*y=y*c := target_eq b y
    have t : a*(x*y)=(x*y)*c := by rw [←mul_assoc,p,mul_assoc,q,mul_assoc]
    apply unop_injective
    apply LinearMap.ext
    intro v
    simp only [e,ite_true,unop_mul,unop_op,unop_smul,Module.End.mul_apply,LinearMap.smul_apply,
      arrow_apply r y q,arrow_apply r x p,Pi.single_eq_same,r.comp x y p q,arrow_apply r (x*y) t]
    exact ((LinearMap.single k F c).map_smul _ _)
  · apply unop_injective
    apply LinearMap.ext
    intro v
    simp only [e,ite_false,unop_zero,unop_mul,unop_op,Module.End.mul_apply,LinearMap.zero_apply,
      arrow_apply r y (target_eq b y),arrow_apply r x (target_eq a x),Pi.single_eq_of_ne (Ne.symm e),
      map_zero,Pi.single_zero]

/-- The unique right D^ω(G)-representation on the total space whose basis operators
are the projective transports on their source fibres. -/
def totalRepresentation : RightRepresentation h n M :=
  TwistedActionAlgebra.lift (thetaCocycle h n) (fun i => op (r.arrow i)) (r.arrow_one n) r.arrow_mul

/-- On E(a,x), the algebra representation acts by ι_{aˣ}r_xπ_a. -/
theorem totalRepresentation_basis (a x : G) :
    (r.totalRepresentation h n (basis h n (a,x))).unop = r.arrow (a,x) :=
  congrArg unop (TwistedActionAlgebra.lift_basis (thetaCocycle h n)
    (fun i => op (r.arrow i)) (r.arrow_one n) r.arrow_mul (a,x))

end CatLib.GradedVec.ConjugationAction
