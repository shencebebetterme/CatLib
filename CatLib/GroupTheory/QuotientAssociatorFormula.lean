/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:29:35 +08:00
-/
module

public import CatLib.GroupTheory.QuotientAssociatorUnique

/-! # The associator of a quotient in an arbitrary choice of section

Use CatLib's forward associator. The multiplication η on the isotropic
kernel has δη = ω⁻¹ there. A gauge adapted to the quotient computes the
resulting class, including the two reassociations involving two carries.
-/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open scoped Classical
variable {E A : Type*} [CommGroup E] [CommGroup A] {L : Subgroup E}
  {ω : E → E → E → A} {c : E → E → A}
set_option maxHeartbeats 600000
variable {B : Type*} [CommGroup B] {p : E →* B} {q : E → A} {β γ : B → B → B → A}
namespace QuotientTwist

/-- The two scalar algebra laws on the kernel. -/
structure Multiplication (p : E →* B) (ω : E → E → E → A) (c : E → E → A)
    (η : p.ker → p.ker → A) : Prop where
  assoc (l m n : p.ker) : associatorCoboundary η l m n = (ω l m n)⁻¹
  comm (l m : p.ker) : η l m / η m l = c l m

/-- Choose a gauge realizing the prescribed multiplication as well as the
braiding on the kernel. -/
theorem exists_gauge [Finite E] [RootableBy A ℕ] (v : Laws ω c)
    (t : QuotientTwist p (fun x => c x x) β)
    {η : p.ker → p.ker → A} (r : Multiplication p ω c η) :
    ∃ j : E → E → A, (∀ x y z, ω x y z = β (p x) (p y) (p z) * associatorCoboundary j x y z) ∧
      (∀ x, ∀ l ∈ p.ker, c x l = j l x / j x l) ∧
      (∀ l m : p.ker, η l m = (j l m)⁻¹) := by
  obtain ⟨d,w,e⟩ := t.crossing
  let V : cocycles E A := ⟨(_, _),v⟩
  let W : cocycles E A := ⟨(_, _),w⟩
  obtain ⟨j,a⟩ := exists_boundary (V / W) (fun x => div_eq_one.mpr (e x).symm)
  have dj (x y z : E) : associatorCoboundary j x y z = ω x y z / β (p x) (p y) (p z) :=
    congrArg (fun u : cocycles E A => u.val.1 x y z) a
  have cj (x l : E) (hl : l ∈ p.ker) : j l x / j x l = c x l := by
    have b : j l x / j x l = c x l / d x (p l) := congrArg (fun u : cocycles E A => u.val.2 x l) a
    rwa [show p l = 1 from hl,crossing_one w t.normalized,div_one] at b
  let u (l m : p.ker) := η l m * j l m
  have assoc (l m n : p.ker) : u l m * u (l*m) n = u m n * u l (m*n) := by
    have b := dj l m n
    rw [show p l = 1 from l.property,t.normalized.left,div_one] at b
    have f := r.assoc l m n
    apply Additive.ofMul.injective
    replace b := congrArg Additive.ofMul b
    replace f := congrArg Additive.ofMul f
    simp only [u,Subgroup.coe_mul,associatorCoboundary,ofMul_div,ofMul_mul,ofMul_inv] at b f ⊢
    linear_combination (norm := abel) -b - f
  have symm (l m : p.ker) : u l m = u m l := by
    exact (div_eq_div_iff_mul_eq_mul.mp ((r.comm l m).trans (cj l m m.property).symm)).trans
      (mul_comm _ _)
  obtain ⟨g,hg⟩ := exists_gauge_of_symmetric u assoc symm
  let f (x : E) := if h : x ∈ p.ker then g ⟨x,h⟩ else 1
  have fl (l : p.ker) : f l = g l := by simp only [f,dite_eq_left l.property]
  let J x y := j x y * (f x * f y) / f (x*y)
  refine ⟨J,fun x y z => ?_,fun x l hl => ?_,fun l m => ?_⟩
  · have b := dj x y z
    apply Additive.ofMul.injective
    replace b := congrArg Additive.ofMul b
    simp only [J,associatorCoboundary,mul_assoc,ofMul_div,ofMul_mul] at b ⊢
    linear_combination (norm := abel) -b
  · rw [← cj x l hl]
    simp only [J,mul_comm l x,mul_comm (f l) (f x),div_div_div_cancel_right,
      mul_div_mul_right_eq_div]
  · have b := hg l m
    change η l m = (j l m * (f l * f m) / f (l*m : p.ker))⁻¹
    rw [fl,fl,fl]
    apply Additive.ofMul.injective
    replace b := congrArg Additive.ofMul b
    simp only [u,ofMul_mul,ofMul_div,ofMul_inv] at b ⊢
    linear_combination (norm := abel) b

variable {s : B → E} (hs : Function.RightInverse s p)

def carry (hs : Function.RightInverse s p) (x y : B) : p.ker :=
  ⟨s x * s y / s (x*y),by rw [MonoidHom.mem_ker,map_div,map_mul,hs x,hs y,hs (x*y),div_self']⟩

/-- A formula for the quotient in the forward associator convention.
Both reassociations at the representative of xyz are retained. -/
def sectionFormula (hs : Function.RightInverse s p) (ω : E → E → E → A)
    (c : E → E → A) (η : p.ker → p.ker → A) (x y z : B) : A :=
  let u := carry hs x y
  let v := carry hs y z
  let w := carry hs (x*y) z
  let t := carry hs x (y*z)
  let r := s (x*y*z)
  (ω (s x) (s y) (s z) * ω r t v * c (s (x*y) * s z) u * η t v) /
  (ω (s x) (s (y*z)) v * ω u (s (x*y)) (s z) * ω r w u * c (s (x*y)) u * η w u)

private theorem identity (j : E → E → A) (b₀ : A) (a b d e f r u v w l : E)
    (ab : a*b=e*u) (bd : b*d=f*v) (ed : e*d=r*w) (af : a*f=r*l) (wu : w*u=l*v) :
    (b₀ * associatorCoboundary j a b d * associatorCoboundary j r l v *
      (j u (e*d) / j (e*d) u) * (j l v)⁻¹) /
    (associatorCoboundary j a f v * associatorCoboundary j u e d *
      associatorCoboundary j r w u * (j u e / j e u) * (j w u)⁻¹) =
    b₀ * ((j b d / j f v * (j a f / j r l)) / (j e d / j r w * (j a b / j e u))) := by
  apply Additive.ofMul.injective
  simp only [associatorCoboundary,ab,bd,ed,af,wu,mul_comm u e,ofMul_div,ofMul_mul,ofMul_inv]
  abel

include hs in
theorem formula_class [Finite E] [RootableBy A ℕ] (v : Laws ω c)
    (t : QuotientTwist p (fun x => c x x) β)
    {η : p.ker → p.ker → A} (m : Multiplication p ω c η) :
    AssociatorCohomologous (sectionFormula hs ω c η) β := by
  obtain ⟨j,h,d,f⟩ := exists_gauge v t m
  have e (x y : B) : s x * s y = s (x*y) * (carry hs x y).val :=
    (mul_div_cancel _ _).symm
  have g (x y z : B) : (carry hs (x*y) z).val * (carry hs x y).val =
      (carry hs x (y*z)).val * (carry hs y z).val := by
    apply mul_left_cancel (a := s (x*y*z))
    rw [← mul_assoc,← e,mul_right_comm (s (x*y)),← e,mul_assoc,
      mul_assoc x y z,← mul_assoc (s (x*(y*z))),← e,mul_assoc,← e]
  have one (l : p.ker) : p l = 1 := l.property
  have ev (x : B) : p (s x) = x := hs x
  refine ⟨fun x y => j (s x) (s y) / j (s (x*y)) (carry hs x y),fun x y z => ?_⟩
  unfold sectionFormula
  dsimp only
  rw [d _ _ (carry hs x y).property,d _ _ (carry hs x y).property,f,f]
  simp only [h,ev,one,t.normalized.left,t.normalized.middle,t.normalized.right,one_mul]
  conv_rhs => rw [associatorCoboundary,← mul_assoc x y z]
  exact identity j _ _ _ _ _ _ (s (x*y*z)) _ _ _ _ (e x y) (e y z) (e (x*y) z)
    (by rw [mul_assoc x y z]; exact e x (y*z)) (g x y z)

include hs in
theorem formula_cocycle [Finite E] [RootableBy A ℕ] (v : Laws ω c)
    (t : QuotientTwist p (fun x => c x x) β)
    {η : p.ker → p.ker → A} (m : Multiplication p ω c η) :
    IsAssociatorCocycle (sectionFormula hs ω c η) := by
  obtain ⟨j,h⟩ := formula_class hs v t m
  rw [show sectionFormula hs ω c η = β * associatorCoboundary j from
    funext fun x => funext fun y => funext (h x y)]
  intro a b d r
  simp only [Pi.mul_apply]
  rw [mul_mul_mul_comm,t.cocycle a b d r,associatorCoboundary_isCocycle j a b d r]
  ac_rfl

end QuotientTwist
end CatLib.AbelianThreeCocycle
