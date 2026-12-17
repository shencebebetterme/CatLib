/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:37:33 +08:00
-/
module

public import CatLib.GroupTheory.TwistedBicharacter
public import CatLib.Models.GradedVec.Twist.DoubleCentralizes

/-! # A central object realizing an invariant twisted bicharacter

For (K,H,B), form the graded space of functions transforming on the right by
B. Twisted left translation makes it a central object. Its fluxes are exactly
K and the group elements acting by scalars on the identity fibre are exactly H.
This construction works over any field and does not need a list of irreducibles.
-/

@[expose] public section
noncomputable section
namespace CatLib.DoubleTriple
open CategoryTheory GradedVec TwistedGradedVec
open scoped Classical
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ} (P : DoubleTriple ω)
local notation "θ" => doubleTheta ω

/-- The fibre F_a vanishes off K. On K its functions satisfy
θ_a(x,t) f(xt) = B(x⁻¹ax,t) f(x) for t ∈ H. -/
def regularFiber (a : G) : Submodule k (G → k) where
  carrier := { f | (a ∉ P.K → f = 0) ∧ ∀ x t, t ∈ P.H →
    (θ a x t : k) * f (x*t) = (P.B (rightConjugation x a) t : k) * f x }
  zero_mem' := ⟨fun _ => rfl, by simp⟩
  add_mem' := by
    rintro f g ⟨hf,ef⟩ ⟨hg,eg⟩
    exact ⟨fun ha => by rw [hf ha,hg ha,zero_add], fun x t ht => by
      simp only [Pi.add_apply,mul_add,ef x t ht,eg x t ht]⟩
  smul_mem' := by
    rintro r f ⟨hf,ef⟩
    refine ⟨fun ha => by rw [hf ha,smul_zero], fun x t ht => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_left_comm,ef x t ht,mul_left_comm]

/-- A function supported on the identity coset H and equal there to B(a,−). -/
def cosetVector {a : G} (ha : a ∈ P.K) : P.regularFiber a := by
  refine ⟨fun x => if x ∈ P.H then (P.B a x : k) else 0, fun h => (h ha).elim, ?_⟩
  intro x t ht
  by_cases hx : x ∈ P.H
  · have e : rightConjugation x a = a :=
      mul_left_cancel ((ConjugationAction.target_eq a x).symm.trans (P.commute ha hx))
    simp only [P.H.mul_mem hx ht, hx, ↓reduceIte, e]
    rw [mul_comm (P.B a t : k)]
    exact congrArg Units.val (P.rows.mul ha hx ht).symm
  · have ne : x*t ∉ P.H := fun h => hx ((P.H.mul_mem_cancel_right ht).mp h)
    simp [hx,ne]

theorem cosetVector_one (n : IsNormalizedAssociator ω) {a : G} (ha : a ∈ P.K) :
    (P.cosetVector ha).val 1 = 1 := by
  simp [cosetVector,P.B_one n ha]

variable (h : IsAssociatorCocycle ω) {a b c : G}

include h in
theorem theta_mul {x : G} (p : a*x=x*b) (y z : G) :
    θ a x y * θ a (x*y) z = θ b y z * θ a x (y*z) := by
  have e : rightConjugation x a = b :=
    mul_left_cancel ((ConjugationAction.target_eq a x).symm.trans p)
  simpa only [e] using doubleTheta_cocycle h a x y z

/-- Translation along ax = xb sends f ∈ F_a to y ↦ θ_a(x,y) f(xy) in F_b. -/
def regularMap (x : G) (p : a*x=x*b) : P.regularFiber a →ₗ[k] P.regularFiber b where
  toFun f := ⟨fun y => (θ a x y : k) * f.val (x*y), by
    constructor
    · intro hb
      have eq := f.property.1 (fun ha => hb (P.mem_conjugate ha p))
      funext y
      simp [eq]
    · intro y t ht
      have e : rightConjugation (x*y) a = rightConjugation y b := by
        have eq : rightConjugation x a = b :=
          mul_left_cancel ((ConjugationAction.target_eq a x).symm.trans p)
        rw [← eq]
        simp [rightConjugation,mul_assoc]
      have step := f.property.2 (x*y) t ht
      rw [e] at step
      rw [← mul_assoc, ← Units.val_mul, ← theta_mul h p, Units.val_mul,
        ← mul_assoc x, mul_assoc, step, mul_left_comm]⟩
  map_add' f g := Subtype.ext (funext fun y => mul_add _ _ _)
  map_smul' r f := Subtype.ext (funext fun y => mul_left_comm _ r _)

theorem regularMap_comp (x y : G) (p : a*x=x*b) (q : b*y=y*c) (t : a*(x*y)=(x*y)*c)
    (f : P.regularFiber a) :
    P.regularMap h y q (P.regularMap h x p f) = (θ a x y : k) • P.regularMap h (x*y) t f := by
  apply Subtype.ext
  funext z
  change (θ b y z : k) * ((θ a x (y*z) : k) * f.val (x*(y*z))) =
    (θ a x y : k) * ((θ a (x*y) z : k) * f.val (x*y*z))
  rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← theta_mul h p, Units.val_mul, mul_assoc x,
    mul_assoc]

variable (n : IsNormalizedAssociator ω)

include n in
theorem regularMap_one (f : P.regularFiber a) :
    P.regularMap h 1 (show a*1=1*a by simp) f = f := by
  apply Subtype.ext
  funext y
  change (θ a 1 y : k) * f.val (1*y) = f.val y
  simp [doubleTheta,n.left,n.middle]

include n in
theorem regularMap_return (x : G) (p : a*x=x*b) (q : b*x⁻¹=x⁻¹*a)
    (f : P.regularFiber a) :
    P.regularMap h x⁻¹ q (P.regularMap h x p f) = (θ a x x⁻¹ : k) • f := by
  rw [P.regularMap_comp h x x⁻¹ p q (by simp)]
  simp only [mul_inv_cancel, P.regularMap_one h n]

/-- The inverse transport along x⁻¹ is corrected by θ_a(x,x⁻¹)⁻¹. -/
def regularTransport (x : G) (p : a*x=x*b) : P.regularFiber a ≃ₗ[k] P.regularFiber b := by
  have q : b*x⁻¹=x⁻¹*a := by rw [eq_inv_mul_iff_mul_eq,← mul_assoc,← p,mul_inv_cancel_right]
  refine LinearEquiv.ofBijective (P.regularMap h x p) ⟨?_,?_⟩
  · intro f g e
    have eq := congrArg (P.regularMap h x⁻¹ q) e
    rw [P.regularMap_return h n x p q, P.regularMap_return h n x p q] at eq
    exact smul_right_injective _ (θ a x x⁻¹).ne_zero eq
  · intro f
    refine ⟨((θ b x⁻¹ x : k)⁻¹) • P.regularMap h x⁻¹ q f, ?_⟩
    have eq := P.regularMap_comp h x⁻¹ x q p (by simp) f
    rw [map_smul,eq]
    simp only [inv_mul_cancel, P.regularMap_one h n, inv_smul_smul₀ (θ b x⁻¹ x).ne_zero]

/-- The graded diagram of the right-equivariant functions F_a. -/
def regularDiagram : Discrete G ⥤ ModuleCat.{u} k :=
  Discrete.functor fun a => ModuleCat.of k (P.regularFiber a)

/-- The projective conjugation action r_y r_x = θ_a(x,y) r_{xy} on the family F. -/
def regularAction : ConjugationAction ω P.regularDiagram where
  transport := P.regularTransport h n
  comp := fun x y p q f => P.regularMap_comp h x y p q
    (by rw [← mul_assoc,p,mul_assoc,q,mul_assoc]) f

variable [Fintype G]

/-- The central object F(K,H,B) given by the equivariant functions. -/
def regularObject : Center (TwistedGradedVec ω h) :=
  let V : TwistedGradedVec ω h := ⟨P.regularDiagram,Set.toFinite _,fun a =>
    inferInstanceAs (Module.Finite k (P.regularFiber a))⟩
  ConjugationAction.centerObject (X := V) h (P.regularAction h n)

/-- The nonzero fluxes of F(K,H,B) are precisely K. -/
theorem regular_support (a : G) : HasFlux (P.regularObject h n) a ↔ a ∈ P.K := by
  change Nontrivial (P.regularFiber a) ↔ _
  constructor
  · intro nt
    obtain ⟨v,hv⟩ := exists_ne (0 : P.regularFiber a)
    exact by_contra fun ne => hv (Subtype.ext (v.property.1 ne))
  · intro ha
    refine ⟨P.cosetVector ha, 0, fun eq => (one_ne_zero : (1 : k) ≠ 0) ?_⟩
    exact (P.cosetVector_one n ha).symm.trans (congrArg (fun v : P.regularFiber a => v.val 1) eq)

/-- The half-braiding with k_x acts by θ_a(x,y) f(xy) on the function model. -/
theorem regular_transport (x : G) (p : a*x=x*b) (v : P.regularFiber a) :
    centralTransport (P.regularObject h n) x p v = P.regularMap h x p v :=
  centralTransport_centerObject (X := (P.regularObject h n).1) (P.regularAction h n) x p v

/-- The equivariance relation and conjugation invariance force r_b = B(a,b) id on F_a. -/
theorem regular_actsBy (ha : a ∈ P.K) (hb : b ∈ P.H) :
    ActsBy (P.regularObject h n) (P.commute ha hb) (P.B a b) := by
  intro f
  change P.regularFiber a at f
  refine (P.regular_transport h n b (P.commute ha hb) f).trans ?_
  apply Subtype.ext
  funext x
  let d := rightConjugation x b
  have hd : d ∈ P.H := P.swap.mem_conjugate hb (ConjugationAction.target_eq b x)
  have q : b*x=x*d := ConjugationAction.target_eq b x
  have e := P.rows.invariant ha hb (ConjugationAction.target_eq a x) q
  change (θ a b x : k) * f.val (b*x) = (P.B a b : k) * f.val x
  apply mul_left_cancel₀ (θ a x d).ne_zero
  rw [q,mul_left_comm, f.property.2 x d hd,← mul_assoc,← Units.val_mul,e,Units.val_mul,mul_assoc]

/-- The identity coset vector detects every element outside H. In particular,
scalar action on F_1 forces b ∈ H. -/
theorem mem_of_regular_scalar {t : kˣ} {p : 1*b=b*1}
    (act : ActsBy (P.regularObject h n) p t) : b ∈ P.H := by
  by_contra ne
  let v := P.cosetVector P.K.one_mem
  have eq : P.regularMap h b p v = (t : k) • v :=
    (P.regular_transport h n b p v).symm.trans (act v)
  have ev := congrArg (fun f : P.regularFiber 1 => f.val 1) eq
  change (θ 1 b 1 : k) * v.val (b*1) = (t : k) * v.val 1 at ev
  have e : v.val b = 0 := by simp [v,cosetVector,ne]
  rw [mul_one,e,mul_zero,P.cosetVector_one n P.K.one_mem,mul_one] at ev
  exact t.ne_zero ev.symm

end CatLib.DoubleTriple
