/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:25:50 +08:00
-/
module

public import CatLib.GroupTheory.EtaleTransfer
public import CatLib.Models.GradedVec.Twist.ConjugationTensor
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Coset sections for the twisted étale algebra A(H,F,γ,ε)

The a-fibre is the direct sum of lines over those xH with x⁻¹ax ∈ F.
Functions on G with a transition rule describe these lines intrinsically.
Choosing representatives only enters the coordinate isomorphism.
See Davydov–Simmons, *On Lagrangian algebras in group-theoretical braided
fusion categories*, §§2.3–2.5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GradedVec TwistedGradedVec
open scoped Classical
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
local notation "θ" => doubleTheta ω

namespace GradedVec.ConjugationAction
variable {V : Discrete G ⥤ ModuleCat.{u} k}
  (r : ∀ {a b : G} (x : G), a*x=x*b → V.obj ⟨a⟩ →ₗ[k] V.obj ⟨b⟩)
  (one : ∀ {a : G} (v : V.obj ⟨a⟩), r 1 (by simp) v = v)
  (comp : ∀ {a b c : G} (x y : G) (p : a*x=x*b) (q : b*y=y*c)
      (t : a*(x*y)=(x*y)*c) (v : V.obj ⟨a⟩),
      r y q (r x p v) = (doubleTheta ω a x y : kˣ).val • r (x*y) t v)

include one comp in
/-- The projective action law and r₁ = id force each r_x to be invertible. -/
theorem bijective_of_comp {a b : G} (x : G) (p : a*x=x*b) :
    Function.Bijective (r x p) := by
  have q : b*x⁻¹=x⁻¹*a := by rw [eq_inv_mul_iff_mul_eq,← mul_assoc,← p,mul_inv_cancel_right]
  have ret (v : V.obj ⟨a⟩) : r x⁻¹ q (r x p v) = (θ a x x⁻¹ : k) • v := by
    rw [comp x x⁻¹ p q (by simp)]
    simp only [mul_inv_cancel,one]
  constructor
  · intro f g e
    have eq := congrArg (r x⁻¹ q) e
    rw [ret,ret] at eq
    exact smul_right_injective _ (θ a x x⁻¹).ne_zero eq
  · intro f
    refine ⟨((θ b x⁻¹ x : k)⁻¹) • r x⁻¹ q f, ?_⟩
    rw [map_smul,comp x⁻¹ x q p (by simp)]
    simp only [inv_mul_cancel,one,inv_smul_smul₀ (θ b x⁻¹ x).ne_zero]

/-- Construct the conjugation action directly from the linear maps r_x. -/
def ofMaps : ConjugationAction ω V where
  transport x p := LinearEquiv.ofBijective (r x p) (bijective_of_comp r one comp x p)
  comp x y p q v := comp x y p q (by rw [← mul_assoc,p,mul_assoc,q,mul_assoc]) v

end GradedVec.ConjugationAction

namespace TwistedEtaleDatum
variable (P : TwistedEtaleDatum ω)

/-- Sections in degree a vanish outside the active cosets and satisfy
f(xt) = R(t,x⁻¹ax) θ_a(x,t)⁻¹ f(x) for t ∈ H. -/
def transferFiber (a : G) : Submodule k (G → k) where
  carrier := { f | (∀ x, ¬ P.active a x → f x = 0) ∧
    ∀ x t, t ∈ P.H → f (x*t) = (P.transition a x t : k) * f x }
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf,ef⟩ ⟨hg,eg⟩
    exact ⟨fun x hx => by simp [hf x hx,hg x hx], fun x t ht => by
      simp only [Pi.add_apply,mul_add,ef x t ht,eg x t ht]⟩
  smul_mem' := by
    rintro r f ⟨hf,ef⟩
    refine ⟨fun x hx => by simp [hf x hx], fun x t ht => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,ef x t ht,mul_left_comm]

variable (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω) {a b c : G}

/-- Left translation r_x f(y) = θ_a(x,y) f(xy) between the fibres a and x⁻¹ax. -/
def translate (x : G) (p : a*x=x*b) : P.transferFiber a →ₗ[k] P.transferFiber b where
  toFun f := ⟨fun y => (θ a x y : k) * f.val (x*y), by
    constructor
    · intro y hy
      dsimp only
      have ne : ¬ P.active a (x*y) := by
        rwa [active,rightConjugation_mul_apply,rightConjugation_target p]
      rw [f.property.1 _ ne,mul_zero]
    · intro y t ht
      dsimp only
      rw [← mul_assoc x, f.property.2 _ _ ht,← mul_assoc,← Units.val_mul,
        P.transition_translate h p,Units.val_mul,mul_assoc]⟩
  map_add' f g := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' r f := Subtype.ext (funext fun _ => mul_left_comm _ r _)

include n in
theorem translate_one (f : P.transferFiber a) :
    P.translate h 1 (show a*1=1*a by simp) f = f := by
  apply Subtype.ext
  funext y
  change (θ a 1 y : k) * f.val (1*y) = f.val y
  simp [doubleTheta,n.left,n.middle]

theorem translate_comp (x y : G) (p : a*x=x*b) (q : b*y=y*c) (t : a*(x*y)=(x*y)*c)
    (f : P.transferFiber a) :
    P.translate h y q (P.translate h x p f) = (θ a x y : k) • P.translate h (x*y) t f := by
  apply Subtype.ext
  funext z
  change (θ b y z : k) * ((θ a x (y*z) : k) * f.val (x*(y*z))) =
    (θ a x y : k) * ((θ a (x*y) z : k) * f.val (x*y*z))
  have eq := doubleTheta_cocycle h a x y z
  rw [rightConjugation_target p] at eq
  rw [← mul_assoc,← Units.val_mul,← eq,Units.val_mul,mul_assoc x,mul_assoc]

/-- The graded family a ↦ A(H,F,γ,ε)_a. -/
def diagram : Discrete G ⥤ ModuleCat.{u} k :=
  Discrete.functor fun a => ModuleCat.of k (P.transferFiber a)

/-- The projective action on the coset sections produces the half-braiding. -/
def sectionAction : ConjugationAction ω P.diagram :=
  ConjugationAction.ofMaps (V := P.diagram) (P.translate h) (P.translate_one h n)
    (P.translate_comp h)

variable [Fintype G]

/-- A(H,F,γ,ε) as an object of the Drinfeld center of Vec_G^ω. -/
def centerObject : Center (TwistedGradedVec ω h) :=
  let V : TwistedGradedVec ω h := ⟨P.diagram,Set.toFinite _,fun a =>
    inferInstanceAs (Module.Finite k (P.transferFiber a))⟩
  ConjugationAction.centerObject (X := V) h (P.sectionAction h n)

/-- The half-braiding with k_x implements r_x f(y) = θ_a(x,y) f(xy). -/
theorem centerObject_transport (x : G) (p : a*x=x*b) (v : P.transferFiber a) :
    centralTransport (P.centerObject h n) x p v = P.translate h x p v :=
  centralTransport_centerObject (X := (P.centerObject h n).1) (P.sectionAction h n) x p v

end TwistedEtaleDatum
end CatLib
