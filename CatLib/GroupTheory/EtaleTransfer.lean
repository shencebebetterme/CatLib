/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:19:37 +08:00
-/
module

public import CatLib.GroupTheory.TwistedEtaleDatum

/-! # Transition functions for transfer from H to G

For a fixed degree a the possible cosets xH are those with x⁻¹ax ∈ F.
Changing a representative x to xt acts on its coordinate by the coefficient
R(t,x⁻¹ax)/θ_a(x,t). Multiplication in the x-coordinate carries both the
conjugation correction Γ_x and the multiplication cochain γ.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
variable {G A : Type*} [Group G] [CommGroup A]

theorem rightConjugation_mul_apply (x y a : G) :
    rightConjugation (x*y) a = rightConjugation y (rightConjugation x a) := by
  simp [rightConjugation,mul_assoc]

theorem rightConjugation_target {x a b : G} (e : a*x = x*b) :
    rightConjugation x a = b := by
  simp [rightConjugation, mul_assoc, e]

namespace TwistedEtaleDatum
variable {ω : G → G → G → A} (P : TwistedEtaleDatum ω)
local notation "θ" => doubleTheta ω
local notation "Γ" => conjugationCochain ω
local notation "c" => rightConjugation

/-- The degree-a line in block xH is present precisely when x⁻¹ax ∈ F. -/
def active (a x : G) : Prop := c x a ∈ P.F

theorem conjugate_mem {a t : G} (ha : a ∈ P.F) (ht : t ∈ P.H) :
    c t a ∈ P.F := by
  simpa [rightConjugation] using P.normal ⟨t⁻¹,P.H.inv_mem ht⟩ ⟨a,ha⟩

theorem active_mul_iff (a x : G) {t : G} (ht : t ∈ P.H) :
    P.active a (x*t) ↔ P.active a x := by
  unfold active
  rw [rightConjugation_mul_apply]
  refine ⟨fun h => ?_,fun h => P.conjugate_mem h ht⟩
  have inv := P.conjugate_mem h (P.H.inv_mem ht)
  rw [← rightConjugation_mul_apply,mul_inv_cancel] at inv
  simpa [rightConjugation] using inv

/-- R(t,a), extended by 1 outside H × F. -/
def transportCoeff (t a : G) : A :=
  if h : t ∈ P.H ∧ a ∈ P.F then P.R ⟨t,h.1⟩ ⟨a,h.2⟩ else 1

/-- γ(a,b), extended by 1 outside F × F. -/
def mulCoeff (a b : G) : A :=
  if h : a ∈ P.F ∧ b ∈ P.F then P.γ ⟨a,h.1⟩ ⟨b,h.2⟩ else 1

theorem transportCoeff_of_mem {a t : G} (ht : t ∈ P.H) (ha : a ∈ P.F) :
    P.transportCoeff t a = P.R ⟨t,ht⟩ ⟨a,ha⟩ := dite_eq_left ⟨ht,ha⟩

theorem mulCoeff_of_mem {a b : G} (ha : a ∈ P.F) (hb : b ∈ P.F) :
    P.mulCoeff a b = P.γ ⟨a,ha⟩ ⟨b,hb⟩ := dite_eq_left ⟨ha,hb⟩

/-- The transition x ↦ xt in degree a has multiplier R(t,x⁻¹ax)/θ_a(x,t). -/
def transition (a x t : G) : A := P.transportCoeff t (c x a) / θ a x t

/-- In the block xH the product coefficient is Γ_x(a,b) γ(x⁻¹ax,x⁻¹bx). -/
def blockProduct (a b x : G) : A := Γ x a b * P.mulCoeff (c x a) (c x b)

variable {a b x y t u : G}
private theorem slide (a x : G) : a*x = x*c x a := by simp [rightConjugation,← mul_assoc]

theorem transition_one (n : IsNormalizedAssociator ω) (ha : P.active a x) :
    P.transition a x 1 = 1 := by
  rw [transition,P.transportCoeff_of_mem P.H.one_mem ha]
  change P.R 1 _ / _ = _
  simp [P.transport_one n,doubleTheta,n.right,n.middle]

theorem transition_unit (n : IsNormalizedAssociator ω) (x : G) (ht : t ∈ P.H) :
    P.transition 1 x t = 1 := by
  rw [transition,map_one,P.transportCoeff_of_mem ht P.F.one_mem]
  change P.R _ 1 / _ = _
  simp [P.transport_unit n,doubleTheta,n.left,n.middle,n.right]

variable (h : IsAssociatorCocycle ω)
include h

/-- Transition functions compose strictly on each active coset. -/
theorem transition_comp (ha : P.active a x) (ht : t ∈ P.H) (hu : u ∈ P.H) :
    P.transition a x t * P.transition a (x*t) u = P.transition a x (t*u) := by
  rw [transition,transition,transition,div_mul_div_comm,doubleTheta_cocycle h,
    rightConjugation_mul_apply, P.transportCoeff_of_mem ht ha,
    P.transportCoeff_of_mem hu (P.conjugate_mem ha ht),
    P.transportCoeff_of_mem (P.H.mul_mem ht hu) ha]
  have eq := P.action ⟨t,ht⟩ ⟨u,hu⟩ ⟨_,ha⟩ ⟨_,P.conjugate_mem ha ht⟩ (slide _ _)
  rw [eq,mul_div_mul_left_eq_div]
  rfl

/-- Left translation r_y(f)(x) = θ_a(y,x) f(yx) respects the transition rule. -/
theorem transition_translate (p : a*y=y*b) (x t : G) :
    θ a y (x*t) * P.transition a (y*x) t = P.transition b x t * θ a y x := by
  have eq := doubleTheta_cocycle h a y x t
  rw [rightConjugation_target p] at eq
  rw [transition,transition,rightConjugation_mul_apply,rightConjugation_target p]
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_eq_div_iff_mul_eq_mul]
  calc
    _ = P.transportCoeff t (c x b) * (θ b x t * θ a y (x*t)) := by ac_rfl
    _ = _ := by rw [← eq]; ac_rfl

/-- The product of two sections again satisfies the transition rule. -/
theorem transition_product (ha : P.active a x) (hb : P.active b x) (ht : t ∈ P.H) :
    P.blockProduct a b (x*t) * (P.transition a x t * P.transition b x t) =
      P.transition (a*b) x t * P.blockProduct a b x := by
  let d := c x a
  let e := c x b
  have prod : P.mulCoeff d e * P.transportCoeff t (d*e) =
      Γ t d e * (P.transportCoeff t d * P.transportCoeff t e *
        P.mulCoeff (c t d) (c t e)) := by
    rw [P.mulCoeff_of_mem ha hb, P.transportCoeff_of_mem ht (P.F.mul_mem ha hb),
      P.transportCoeff_of_mem ht ha, P.transportCoeff_of_mem ht hb,
      P.mulCoeff_of_mem (P.conjugate_mem ha ht) (P.conjugate_mem hb ht)]
    exact P.product ⟨t,ht⟩ ⟨d,ha⟩ ⟨e,hb⟩ ⟨_,P.conjugate_mem ha ht⟩
      ⟨_,P.conjugate_mem hb ht⟩ (slide _ _) (slide _ _)
  simp only [blockProduct,transition,rightConjugation_mul_apply,map_mul]
  rw [div_mul_div_comm,← mul_div_assoc,div_mul_eq_mul_div,div_eq_div_iff_mul_eq_mul]
  calc
    _ = (θ (a*b) x t * Γ (x*t) a b) * (P.transportCoeff t d * P.transportCoeff t e *
        P.mulCoeff (c t d) (c t e)) := by dsimp only [d,e]; ac_rfl
    _ = (θ a x t * θ b x t * Γ x a b) * (P.mulCoeff d e * P.transportCoeff t (d*e)) := by
      rw [← doubleTheta_conjugationCochain h,prod,mul_assoc]
    _ = _ := by dsimp only [d,e]; ac_rfl

/-- In each coset block the product has associator ω, independent of the
representative x ∈ G. -/
theorem blockProduct_assoc {d : G} (ha : P.active a x) (hb : P.active b x)
    (hd : P.active d x) :
    P.blockProduct a b x * P.blockProduct (a*b) d x =
      ω a b d * (P.blockProduct b d x * P.blockProduct a (b*d) x) := by
  have gauge := (conjugationCochain_gauge h x).coherence a b d
  simp only [blockProduct,map_mul]
  rw [P.mulCoeff_of_mem ha hb,P.mulCoeff_of_mem (P.F.mul_mem ha hb) hd,
    P.mulCoeff_of_mem hb hd,P.mulCoeff_of_mem ha (P.F.mul_mem hb hd)]
  rw [mul_mul_mul_comm]
  erw [P.assoc ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,hd⟩, ← mul_assoc, gauge]
  rw [mul_mul_mul_comm (Γ x b d) (P.γ _ _)]
  simp only [mul_assoc]
  rfl

/-- Changing the frame from x to yx implements the diagonal Γ_y action. -/
theorem blockProduct_translate (a b x y : G) :
    θ (a*b) y x * P.blockProduct a b (y*x) =
      Γ y a b * P.blockProduct (c y a) (c y b) x * (θ a y x * θ b y x) := by
  simp only [blockProduct, rightConjugation_mul_apply]
  rw [← mul_assoc,← doubleTheta_conjugationCochain h]
  ac_rfl

omit h in
/-- In active blocks e_a e_b = e_b r_b(e_a), with r_b shifting x to bx. -/
theorem blockProduct_comm (ha : P.active a x) (hb : P.active b x) :
    P.blockProduct a b x = P.blockProduct b (c b a) x * θ a b x *
      P.transition a x (c x b) := by
  have hc : c x (c b a) = c (c x b) (c x a) := by
    rw [← rightConjugation_mul_apply,← rightConjugation_mul_apply,← slide]
  have ht := P.le hb
  have hd : c x (c b a) ∈ P.F := hc.symm ▸ P.conjugate_mem ha ht
  have eq : P.mulCoeff (c x a) (c x b) =
      P.transportCoeff (c x b) (c x a) * P.mulCoeff (c x b) (c x (c b a)) := by
    rw [P.mulCoeff_of_mem ha hb,P.transportCoeff_of_mem ht ha,P.mulCoeff_of_mem hb hd]
    exact P.comm _ _ _ (Subtype.ext (by change c x a * c x b = c x b * c x (c b a); rw [hc,← slide]))
  rw [blockProduct,blockProduct,eq,transition,
    mul_right_comm (Γ x b (c b a)),conjugationCochain_crossing, mul_right_comm (Γ x a b),
    mul_assoc, mul_div_cancel]
  ac_rfl

omit h in
theorem blockProduct_one_left (n : IsNormalizedAssociator ω) (ha : P.active a x) :
    P.blockProduct 1 a x = P.γ 1 1 := by
  have unit := P.assoc.left_unit ⟨c x a,ha⟩
  rw [n.left,inv_one,inv_mul_eq_one] at unit
  rw [blockProduct,map_one,P.mulCoeff_of_mem P.F.one_mem ha]
  have e : Γ x 1 a = 1 := by simp [conjugationCochain,n.left,n.middle]
  rw [e,one_mul]
  exact unit.symm

omit h in
theorem blockProduct_one_right (n : IsNormalizedAssociator ω) (ha : P.active a x) :
    P.blockProduct a 1 x = P.γ 1 1 := by
  have unit := P.assoc.right_unit ⟨c x a,ha⟩
  rw [n.right,inv_mul_eq_one] at unit
  rw [blockProduct,map_one,P.mulCoeff_of_mem ha P.F.one_mem]
  have e : Γ x a 1 = 1 := by simp [conjugationCochain,n.right,n.middle]
  rw [e,one_mul]
  exact unit.symm

end TwistedEtaleDatum
end CatLib
