/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:40:28 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Transgression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # Induction of twisted permutation sectors

Fix a flux `g` and a subgroup `H ≤ C_G(g)`. Choose lifts `s i` of the
simple labels of an orbit (for instance right cosets of `H`). In these
coordinates arrows between any two labels are indexed by `H`. We keep the
indices explicit so all composition laws are equations in groups.

Restriction and induction are inverse on cochains modulo changes of
basis of the transport lines. This is the scalar part of the centralizer
description in Kong, Tian and Zhou, Theorem 3.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Orbit

variable {G A I : Type*} [Group G] [CommGroup A] {g : G} {H : Subgroup (Stab g)}
  {π : G → G → G → G → A} (s : I → G)

/-- Flux at a label of the orbit. -/
def flux (g : G) (i : I) := rightConjugation (s i) g

/-- The arrow labelled by `x` in coordinates at the basepoint. -/
def arrow (i j : I) (x : H) : G := (s i)⁻¹ * x.val.val * s j

theorem triangle (i j : I) (x : H) : s i * arrow s i j x = x.val.val * s j := by
  simp [arrow, ← mul_assoc]

theorem compose (i j k : I) (x y : H) :
    arrow s i j x * arrow s j k y = arrow s i k (x*y) := by
  apply mul_left_cancel (a := s i)
  rw [← mul_assoc, triangle, triangle, mul_assoc, triangle, Subgroup.coe_mul, Subgroup.coe_mul,
    mul_assoc]

theorem target (i j : I) (x : H) :
    rightConjugation (arrow s i j x) (flux s g i) = flux s g j := by
  apply mul_left_cancel (a := arrow s i j x)
  apply mul_left_cancel (a := s i)
  rw [slide, ← mul_assoc, ← mul_assoc, triangle, flux, slide, mul_assoc g, triangle,
    mul_assoc, flux, slide, ← mul_assoc, ← mul_assoc, Subgroup.mem_centralizer_singleton_iff.mp x.val.property]

/-- Change of section for the two-dimensional associativity constraint. -/
def correction (π : G → G → G → G → A) (i j k : I) (x y : H) : A :=
  loop π g x.val.val y.val.val (s k) * loop π g (s i) (arrow s i j x) (arrow s j k y) /
    loop π g x.val.val (s j) (arrow s j k y)

/-- The tetrahedron for the induced associator. -/
def twist (π : G → G → G → G → A) (i j k l : I) (x y z : H) : A :=
  loop π (flux s g i) (arrow s i j x) (arrow s j k y) (arrow s k l z)

/-- The prism relating a transported triple of arrows to the three loops
at the chosen flux. The two associators differ by the boundary of its sides. -/
theorem prism (h : IsFourCocycle π) (i j k l : I) (x y z : H) :
    correction s π i j k x y * correction s π i k l (x*y) z * twist s π i j k l x y z =
      transgress π g x y z *
        (correction s π j k l y z * correction s π i j l x (y*z)) := by
  have p := congrArg Additive.ofMul (loop_cocycle h g x.val.val y.val.val z.val.val (s l))
  have q := congrArg Additive.ofMul (loop_cocycle h g x.val.val y.val.val (s k) (arrow s k l z))
  have r := congrArg Additive.ofMul (loop_cocycle h g x.val.val (s j) (arrow s j k y) (arrow s k l z))
  have t := congrArg Additive.ofMul (loop_cocycle h g (s i) (arrow s i j x) (arrow s j k y)
    (arrow s k l z))
  apply Additive.ofMul.injective
  simp only [correction, twist, flux, transgress, fixed, triangle, compose, Subgroup.coe_mul,
    ofMul_mul, ofMul_div] at p q r t ⊢
  linear_combination (norm := abel) p - q + r - t

/-- Associativity for the transport lines of a twisted permutation action. -/
def Coherent (π : G → G → G → G → A) (T : I → I → I → H → H → A) : Prop :=
  ∀ i j k l x y z, T i j k x y * T i k l (x*y) z = twist s π i j k l x y z *
    (T j k l y z * T i j l x (y*z))

/-- Induce from an algebra cochain on the stabilizer. -/
def induce (π : G → G → G → G → A) (ψ : H → H → A) (i j k : I) (x y : H) : A :=
  ψ x y / correction s π i j k x y

theorem coherent_induce (h : IsFourCocycle π) {ψ : H → H → A}
    (e : IsSubgroupAlgebraCochain (transgress π g) H ψ) :
    Coherent s π (induce s π ψ) := by
  intro i j k l x y z
  have p := congrArg Additive.ofMul (prism s h i j k l x y z)
  have q := congrArg Additive.ofMul (e x y z)
  apply Additive.ofMul.injective
  simp only [induce, ofMul_mul, ofMul_div] at p q ⊢
  linear_combination (norm := abel) q - p

variable {s} {o : I} {T U : I → I → I → H → H → A}

theorem restrict (base : s o = 1) (e : Coherent s π T) :
    IsSubgroupAlgebraCochain (transgress π g) H (T o o o) := by
  intro x y z
  have f : flux s g o = g := by simp [flux, base, rightConjugation]
  simpa only [twist, f, arrow, base, inv_one, one_mul, mul_one, transgress] using
    e o o o o x y z

theorem restrict_induce (base : s o = 1) (n : Normalized π) (ψ : H → H → A) :
    induce s π ψ o o o = ψ := by
  funext x y
  simp [induce, correction, base, loop, n.one_left, n.one_second, n.one_third, n.one_right]

/-- Changes of bases on all the one-dimensional transport spaces. -/
def Gauge (T U : I → I → I → H → H → A) : Prop :=
  ∃ f : I → I → H → A, ∀ i j k x y,
    T i j k x y / U i j k x y = f i j x * f j k y / f i k (x*y)

/-- The corresponding change of basis on the stabilizer. -/
def BaseGauge (ψ φ : H → H → A) : Prop :=
  ∃ f : H → A, ∀ x y, ψ x y / φ x y = f x * f y / f (x*y)

theorem gauge_iff (o : I) (e : Coherent s π T) (d : Coherent s π U) :
    Gauge T U ↔ BaseGauge (T o o o) (U o o o) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f o o, hf o o o⟩
  rintro ⟨b, hb⟩
  let R := fun i j k x y => T i j k x y / U i j k x y
  have assoc (i j k l : I) (x y z : H) :
      R i j k x y * R i k l (x*y) z = R j k l y z * R i j l x (y*z) := by
    unfold R
    rw [div_mul_div_comm, div_mul_div_comm, e, d, mul_div_mul_left_eq_div]
  refine ⟨fun i j x => R o i j 1 x * b x / R o o j x 1, ?_⟩
  intro i j k x y
  have p := congrArg Additive.ofMul (assoc o i j k 1 x y)
  have q := congrArg Additive.ofMul (assoc o o j k x 1 y)
  have r := congrArg Additive.ofMul (assoc o o o k x y 1)
  have a : R o o o x y = b x * b y / b (x*y) := hb x y
  have t := congrArg Additive.ofMul a
  change R i j k x y = _
  apply Additive.ofMul.injective
  simp only [one_mul, mul_one, ofMul_mul, ofMul_div] at p q r t ⊢
  linear_combination (norm := abel) q - p - r + t

/-- At fixed orbit coordinates, restriction is a bijection of isomorphism
classes of scalar transport data. Induction divides by the prism correction. -/
def classification (base : s o = 1) (h : IsFourCocycle π) (n : Normalized π)
    (H : Subgroup (Stab g)) :
    Quot (fun T U : {T : I → I → I → H → H → A // Coherent s π T} => Gauge T.val U.val) ≃
      Quot (fun ψ φ : {ψ : H → H → A // IsSubgroupAlgebraCochain (transgress π g) H ψ} =>
        BaseGauge ψ.val φ.val) where
  toFun := Quot.map (fun T => ⟨T.val o o o, restrict base T.property⟩)
    fun T U => (gauge_iff o T.property U.property).mp
  invFun := Quot.map (fun ψ => ⟨induce s π ψ.val, coherent_induce s h ψ.property⟩) (by
    intro ψ φ e
    apply (gauge_iff o (coherent_induce s h ψ.property) (coherent_induce s h φ.property)).mpr
    rw [restrict_induce base n, restrict_induce base n]
    exact e)
  left_inv := by
    intro a
    induction a using Quot.inductionOn with
    | _ T =>
      apply Quot.sound
      apply (gauge_iff o (coherent_induce s h (restrict base T.property)) T.property).mpr
      rw [restrict_induce base n]
      exact ⟨fun _ => 1, by intros; simp⟩
  right_inv := by
    intro a
    induction a using Quot.inductionOn with
    | _ ψ =>
      apply Quot.sound
      change BaseGauge (induce s π ψ.val o o o) ψ.val
      rw [restrict_induce base n]
      exact ⟨fun _ => 1, by intros; simp⟩

/-- The obstruction to an orbit sector is precisely the restricted third class. -/
theorem exists_iff {K B : Type*} [Group K] [CommGroup B]
    {ω : K → K → K → K → B} {k : K} {r : I → K} (base : r o = 1)
    (h : IsFourCocycle ω) (D : Subgroup (Stab k)) :
    (∃ T : I → I → I → D → D → B, Coherent r ω T) ↔
      ∃ ψ, IsSubgroupAlgebraCochain (transgress ω k) D ψ :=
  ⟨fun ⟨_, e⟩ => ⟨_, restrict base e⟩, fun ⟨_, e⟩ => ⟨_, coherent_induce r h e⟩⟩

end CatLib.TwoCategory.Pointed.Orbit
