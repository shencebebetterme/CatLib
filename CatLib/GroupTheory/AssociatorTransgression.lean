/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:15:15 +08:00
-/
module

public import CatLib.GroupTheory.SubgroupAlgebraCochain
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Conjugation cochains of a multiplicative associator

The coefficient θ is a two-cocycle on the conjugation action groupoid.
The coefficient γ compares ω to its pullback by an inner automorphism.
These are the multiplication and coproduct coefficients of the twisted double.
See Witherspoon, *The representation ring of the twisted quantum double of
a finite group*, §1, and Natale, *On the equivalence of module categories
over a group-theoretical fusion category*, Theorem 1.1.
-/

@[expose] public section
namespace CatLib
variable {G A : Type*} [Group G] [CommGroup A] (ω : G → G → G → A)

/-- An inhomogeneous three-cochain is normalized if its value is 1 whenever
any of its arguments is the group identity. -/
structure IsNormalizedAssociator : Prop where
  left (a b : G) : ω 1 a b = 1
  middle (a b : G) : ω a 1 b = 1
  right (a b : G) : ω a b 1 = 1

/-- Right conjugation by x is the automorphism a ↦ x⁻¹ax. -/
abbrev rightConjugation (x : G) : G ≃* G := MulAut.conj x⁻¹

private theorem slide (x a : G) : x * rightConjugation x a = a * x := by
  simp [rightConjugation, ← mul_assoc]

private theorem conjugate_twice (x y a : G) :
    rightConjugation y (rightConjugation x a) = rightConjugation (x*y) a := by
  simp [rightConjugation, mul_assoc]

/-- The transgression θ_g(x,y) = ω(g,x,y)ω(x,y,g^(xy))/ω(x,g^x,y),
where g^x = x⁻¹gx. -/
def doubleTheta (g x y : G) : A :=
  ω g x y * ω x y (rightConjugation (x*y) g) / ω x (rightConjugation x g) y

/-- The conjugation correction γ_x(a,b) = ω(a,b,x)ω(x,a^x,b^x)/ω(a,x,b^x). -/
def conjugationCochain (x a b : G) : A :=
  ω a b x * ω x (rightConjugation x a) (rightConjugation x b) / ω a x (rightConjugation x b)

/-- The mixed identity Γ_x(b,aᵇ)θ_a(b,x) = Γ_x(a,b)θ_a(x,bˣ)
expresses equivariance of the crossing. It holds for every three-cochain. -/
theorem conjugationCochain_crossing (a b x : G) :
    conjugationCochain ω x b (rightConjugation b a) * doubleTheta ω a b x =
      conjugationCochain ω x a b * doubleTheta ω a x (rightConjugation x b) := by
  apply Additive.ofMul.injective
  simp only [doubleTheta,conjugationCochain,slide,conjugate_twice,ofMul_mul,ofMul_div]
  abel

variable {ω} (h : IsAssociatorCocycle ω)
private abbrev w (a b c : G) : Additive A := Additive.ofMul (ω a b c)

local notation "W" => w (ω := ω)

include h in
private theorem pentagon (a b c d : G) :
    W (a*b) c d + W a b (c*d) = W a b c + W a (b*c) d + W b c d := h a b c d

include h
/-- The product coefficients satisfy θ_g(x,y)θ_g(xy,z) = θ_{g^x}(y,z)θ_g(x,yz).
This is twisted associativity on the conjugation action groupoid. -/
theorem doubleTheta_cocycle (g x y z : G) :
    doubleTheta ω g x y * doubleTheta ω g (x*y) z =
      doubleTheta ω (rightConjugation x g) y z * doubleTheta ω g x (y*z) := by
  let a := rightConjugation x g
  let b := rightConjugation y a
  let c := rightConjugation z b
  have ha : x*a = g*x := slide x g
  have hb : y*b = a*y := slide y a
  have hc : z*c = b*z := slide z b
  have eq : (W g x y + W x y b - W x a y) + (W g (x*y) z + W (x*y) z c - W (x*y) b z) =
      (W a y z + W y z c - W y b z) + (W g x (y*z) + W x (y*z) c - W x a (y*z)) := by
    have p := pentagon h g x y z
    have q := pentagon h x a y z
    have r := pentagon h x y b z
    have s := pentagon h x y z c
    rw [ha] at q
    rw [hb] at r
    rw [hc] at s
    linear_combination (norm := abel) q - p - r + s
  simpa only [a, b, c, doubleTheta, conjugate_twice, mul_assoc, w, toMul_add, toMul_sub, toMul_ofMul] using congrArg Additive.toMul eq

/-- The cochain γ supplies the gauge ω^x = ω · δγ_x. -/
theorem conjugationCochain_gauge (x : G) :
    IsAssociatorGauge (fun a b c => ω (rightConjugation x a) (rightConjugation x b) (rightConjugation x c))
      ω (conjugationCochain ω x) := by
  intro a b c
  let a' := rightConjugation x a
  let b' := rightConjugation x b
  let c' := rightConjugation x c
  have eq : (W a b x + W x a' b' - W a x b') +
      (W (a*b) c x + W x (a'*b') c' - W (a*b) x c') + W a' b' c' =
      W a b c + (W b c x + W x b' c' - W b x c') + (W a (b*c) x + W x a' (b'*c') - W a x (b'*c')) := by
    have p := pentagon h a b c x
    have q := pentagon h a b x c'
    have r := pentagon h a x b' c'
    have s := pentagon h x a' b' c'
    rw [show x*c' = c*x from slide ..] at q
    rw [show x*b' = b*x from slide ..] at r
    rw [show x*a' = a*x from slide ..] at s
    linear_combination (norm := abel) p - q + r - s
  rw [associatorCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq']
  simp only [conjugationCochain, map_mul]
  simpa only [w, a', b', c', toMul_add, toMul_sub, toMul_ofMul,
    mul_assoc, mul_comm, mul_left_comm] using congrArg Additive.toMul eq

/-- The compatibility between θ and γ makes the twisted-double coproduct
multiplicative on composable arrows in the conjugation groupoid. -/
theorem doubleTheta_conjugationCochain (a b x y : G) :
    doubleTheta ω a x y * doubleTheta ω b x y * conjugationCochain ω x a b *
        conjugationCochain ω y (rightConjugation x a) (rightConjugation x b) =
      doubleTheta ω (a*b) x y * conjugationCochain ω (x*y) a b := by
  let a' := rightConjugation x a
  let b' := rightConjugation x b
  let a'' := rightConjugation y a'
  let b'' := rightConjugation y b'
  have eq :
      (W a x y + W x y a'' - W x a' y) + (W b x y + W x y b'' - W x b' y) +
        (W a b x + W x a' b' - W a x b') + (W a' b' y + W y a'' b'' - W a' y b'') =
      (W (a*b) x y + W x y (a''*b'') - W x (a'*b') y) +
        (W a b (x*y) + W (x*y) a'' b'' - W a (x*y) b'') := by
    have p := pentagon h a b x y
    have q := pentagon h a x b' y
    have r := pentagon h a x y b''
    have s := pentagon h x a' b' y
    have t := pentagon h x a' y b''
    have u := pentagon h x y a'' b''
    rw [show x*b' = b*x from slide ..] at q
    rw [show y*b'' = b'*y from slide ..] at r t
    rw [show x*a' = a*x from slide ..] at s t
    rw [show y*a'' = a'*y from slide ..] at u
    linear_combination (norm := abel) q - p - r - s + t - u
  simpa only [w, a', b', a'', b'', toMul_add, toMul_sub, toMul_ofMul, doubleTheta,
    conjugationCochain, map_mul, conjugate_twice] using congrArg Additive.toMul eq

/-- Multiplication by γ_x corrects the pullback of a subgroup multiplication cochain.
Its domain is the conjugate subgroup, written as the preimage under a ↦ x⁻¹ax. -/
theorem conjugationCochain_subgroup (x : G) (H : Subgroup G) (ψ : H → H → A)
    (hψ : IsSubgroupAlgebraCochain ω H ψ) :
    let f := (rightConjugation x).toMonoidHom
    IsSubgroupAlgebraCochain ω (H.comap f) (fun a b =>
      conjugationCochain ω x a b * ψ (f.subgroupComap H a) (f.subgroupComap H b)) := by
  intro f a b c
  let j := conjugationCochain ω x
  let π := f.subgroupComap H
  have eq := (conjugationCochain_gauge h x).coherence a.val b.val c.val
  change j a b * j (a.val*b.val) c * ω (π a) (π b) (π c) = ω a b c * j b c * j a (b.val*c.val) at eq
  have p := hψ (π a) (π b) (π c)
  change (j a b * ψ (π a) (π b)) * (j (a.val*b.val) c * ψ (π (a*b)) (π c)) =
    ω a b c * ((j b c * ψ (π b) (π c)) * (j a (b.val*c.val) * ψ (π a) (π (b*c))))
  rw [map_mul, map_mul]
  calc
    _ = (j a b * j (a.val*b.val) c) * (ψ (π a) (π b) * ψ (π a * π b) (π c)) := by ac_rfl
    _ = _ := by rw [p, ← mul_assoc, eq]; ac_rfl

/-- On C_G(g) the transgression is a group two-cocycle. Its values are the
factor set of the projective centralizer representations in the twisted double. -/
theorem doubleTheta_centralizer (g : G) (x y z : Subgroup.centralizer ({g} : Set G)) :
    doubleTheta ω g x y * doubleTheta ω g (x*y).val z =
      doubleTheta ω g y z * doubleTheta ω g x (y*z).val := by
  have comm := Subgroup.mem_centralizer_singleton_iff.mp x.property
  have fixed : rightConjugation x.val g = g := by
    apply mul_left_cancel (a := x.val)
    exact (slide x.val g).trans comm.symm
  simpa only [fixed, Subgroup.coe_mul] using doubleTheta_cocycle h g x.val y.val z.val

end CatLib
