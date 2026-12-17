/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:46:33 +08:00
-/
module

public import CatLib.GroupTheory.QuadraticBicharacter
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.SetTheory.Cardinal.NatCard

/-! # The pointwise orthogonal stabilizer of a pre-metric group in its double

Davydov–Nikshych, §5. The quadratic condition alone implies invertibility
for finite groups, by polarizing it and testing a putative kernel element.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedPicard
open AbelianThreeCocycle
variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- Orthogonal automorphisms with composition as multiplication. -/
def orthogonal (q : G → A) : Subgroup (MulAut G) where
  carrier := {g | ∀ x, q (g x) = q x}
  one_mem' _ := rfl
  mul_mem' {_g h} u v x := (u (h x)).trans (v x)
  inv_mem' {g} u x := (u (g.symm x)).symm.trans (congrArg q (g.apply_symm_apply x))

variable (q : quadraticForms G A)

/-- Equation (69). -/
def double (z : G × (G →* A)) := z.2 z.1 * q.val z.1

/-- The orthogonal transformations of the double trivial on the positive copy. -/
def fixed : Subgroup (MulAut (G × (G →* A))) where
  carrier := {g | (∀ z, double q (g z) = double q z) ∧ ∀ x, g (x,1) = (x,1)}
  one_mem' := ⟨fun _ => rfl,fun _ => rfl⟩
  mul_mem' {g h} u v := ⟨fun z => (u.1 (h z)).trans (v.1 z),fun x =>
    (congrArg g (v.2 x)).trans (u.2 x)⟩
  inv_mem' {g} u := ⟨fun z => (u.1 (g.symm z)).symm.trans
    (congrArg (double q) (g.apply_symm_apply z)),fun x => g.symm_apply_eq.mpr (u.2 x).symm⟩

theorem q_one : q.val 1 = 1 := by
  have e : polar q.val 1 1 = 1 := (bilinear q 1).map_one
  simpa [polar] using e

theorem q_mul (x y : G) : q.val (x*y) = bilinear q x y * (q.val x * q.val y) :=
  (div_mul_cancel _ _).symm

theorem symm (x y : G) : bilinear q x y = bilinear q y x := by
  change polar q.val x y = polar q.val y x
  simp only [polar,mul_comm]

theorem pairing (z w : G × (G →* A)) :
    polar (double q) z w = z.2 w.1 * w.2 z.1 * bilinear q z.1 w.1 := by
  simp only [polar,double,Prod.fst_mul,Prod.snd_mul,MonoidHom.mul_apply,map_mul,q_mul q]
  apply Additive.ofMul.injective
  simp only [ofMul_div,ofMul_mul]
  abel

variable {q}

/-- Record the degree of the image of a pure character. -/
def shift (g : fixed q) : (G →* A) →* G :=
  (MonoidHom.fst _ _).comp (g.val.toMonoidHom.comp (MonoidHom.inr _ _))

theorem coordinates (g : fixed q) (a : G) (χ : G →* A) :
    g.val (a,χ) = (a * shift g χ,χ / bilinear q (shift g χ)) := by
  have t (x : G) : g.val (x,χ) = (x * shift g χ,(g.val (1,χ)).2) := by
    rw [show (x,χ) = (x,(1 : G →* A)) * (1,χ) by simp,map_mul,g.property.2 x]
    exact Prod.ext rfl (one_mul _)
  rw [t]
  refine Prod.ext rfl (MonoidHom.ext fun x => ?_)
  have e : polar (double q) (g.val (1,χ)) (g.val (x,1)) =
      polar (double q) (1,χ) (x,1) := by
    rw [polar,polar,← map_mul,g.property.1,g.property.1,g.property.1]
  rw [g.property.2,pairing,pairing] at e
  simp only [MonoidHom.one_apply,mul_one,map_one] at e
  change (g.val (1,χ)).2 x = χ x / bilinear q (shift g χ) x
  rw [← e]
  exact (mul_div_cancel_right _ _).symm

/-- Condition (ii) of Proposition 5.11. -/
def Admissible (q : quadraticForms G A) (f : (G →* A) →* G) : Prop :=
  ∀ χ, χ (f χ) = q.val (f χ)

theorem eval_double (q : quadraticForms G A) (x y : G) (χ : G →* A) :
    double q (x*y,χ / bilinear q y) = double q (x,χ) * (χ y / q.val y) := by
  simp only [double,MonoidHom.div_apply,map_mul,q_mul q,bilinear_self,symm q y x]
  apply Additive.ofMul.injective
  simp only [ofMul_div,ofMul_mul]
  abel

theorem admissible (g : fixed q) : Admissible q (shift g) := by
  intro χ
  have t := g.property.1 (1,χ)
  rw [coordinates,eval_double] at t
  exact div_eq_one.mp (mul_left_cancel (t.trans (mul_one _).symm))

variable {f : (G →* A) →* G}

theorem Admissible.polarize (h : Admissible q f) (χ ψ : G →* A) :
    χ (f ψ) * ψ (f χ) = bilinear q (f χ) (f ψ) := by
  have e := h (χ*ψ)
  simp only [map_mul,MonoidHom.mul_apply,h χ,h ψ,q_mul q] at e
  apply mul_right_cancel (b := q.val (f χ) * q.val (f ψ))
  exact (show _ = _ by ac_rfl).trans e

def residual (q : quadraticForms G A) (f : (G →* A) →* G) : (G →* A) →* (G →* A) :=
  MonoidHom.id _ / (bilinear q).comp f

theorem Admissible.injective (h : Admissible q f) : Function.Injective (residual q f) := by
  apply (injective_iff_map_eq_one _).mpr
  intro χ e
  have d : χ = bilinear q (f χ) := div_eq_one.mp e
  have u (ψ : G →* A) : ψ (f χ) = 1 := by
    have t := h.polarize χ ψ
    conv_lhs at t => lhs; rw [d]
    exact mul_left_cancel (t.trans (mul_one _).symm)
  exact MonoidHom.ext fun x => (DFunLike.congr_fun d x).trans
    ((symm q _ _).trans (u (bilinear q x)))

def transform (q : quadraticForms G A) (f : (G →* A) →* G) :
    (G × (G →* A)) →* (G × (G →* A)) :=
  ((MonoidHom.fst _ _) * f.comp (MonoidHom.snd _ _)).prod
    ((residual q f).comp (MonoidHom.snd _ _))

theorem Admissible.bijective [Finite (G →* A)] (h : Admissible q f) :
    Function.Bijective (residual q f) := Finite.injective_iff_bijective.mp h.injective

variable [Finite (G →* A)]

def Admissible.element (h : Admissible q f) : fixed q := by
  have b : Function.Bijective (transform q f) := by
    constructor
    · rintro ⟨a,χ⟩ ⟨b,ψ⟩ e
      obtain rfl := h.injective (show residual q f χ = residual q f ψ from congrArg Prod.snd e)
      exact Prod.ext (mul_right_cancel (show a * f χ = b * f χ from congrArg Prod.fst e)) rfl
    · rintro ⟨a,χ⟩
      obtain ⟨ψ,rfl⟩ := h.bijective.2 χ
      exact ⟨(a / f ψ,ψ),Prod.ext (div_mul_cancel _ _) rfl⟩
  refine ⟨MulEquiv.ofBijective _ b,fun z => ?_,fun a => ?_⟩
  · exact (eval_double q z.1 (f z.2) z.2).trans (by rw [h z.2,div_self',mul_one])
  · exact Prod.ext (by change a * f 1 = a; rw [map_one,mul_one]) (map_one (residual q f))

theorem shift_element (h : Admissible q f) : shift h.element = f :=
  MonoidHom.ext fun χ => one_mul (f χ)

omit [Finite (G →* A)] in
theorem shift_injective : Function.Injective (shift (q := q)) := by
  intro g t e
  apply Subtype.ext
  apply MulEquiv.ext
  rintro ⟨a,χ⟩
  rw [coordinates,coordinates,e]

/-- Proposition 5.11. The inverse sends a stabilizer element to its shift. -/
def parameters (q : quadraticForms G A) : {f // Admissible q f} ≃ fixed q where
  toFun f := f.property.element
  invFun g := ⟨shift g,admissible g⟩
  left_inv f := Subtype.ext (shift_element f.property)
  right_inv g := shift_injective (shift_element (admissible g))

omit [Finite (G →* A)] in
/-- Equation (77) in multiplicative notation. -/
theorem shift_mul (g h : fixed q) (χ : G →* A) :
    shift (g*h) χ = shift g χ * shift h χ / shift g (bilinear q (shift h χ)) := by
  change (g.val (h.val (1,χ))).1 = _
  rw [coordinates,coordinates]
  simp [div_eq_mul_inv,mul_assoc,mul_left_comm]

end CatLib.PointedPicard
