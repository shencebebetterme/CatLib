/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:35:16 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.EtaleProduct
public import CatLib.Models.GradedVec.Twist.CentralUnit
public import CatLib.FusionCategory.Center.Linear
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-! # The commutative algebra A(H,F,γ,ε) in Z(Vec_G^ω)

The Γ coefficient in the coset product intertwines the tensor half-braiding.
On moving the first input past the second, the frame changes from x to bx.
For a nonzero second coordinate, x⁻¹bx belongs to F, so the transition
rule and the commutativity equation for γ apply.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec
open scoped Classical
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    {a b : G}
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local notation "Vₚ" => P.diagram
local notation "θ" => doubleTheta ω
local notation "Γ" => conjugationCochain ω
local notation "c" => rightConjugation

/-- Translation of the product satisfies r_y(fg) = Γ_y(a,b) r_y(f)r_y(g). -/
theorem translate_product (y : G) (p : (a*b)*y=y*(c y a*c y b))
    (f : P.transferFiber a) (g : P.transferFiber b) :
    P.translate h y p (P.sectionProduct h rfl f g) =
      (Γ y a b : k) • P.sectionProduct h rfl
        (P.translate h y (ConjugationAction.target_eq a y) f)
        (P.translate h y (ConjugationAction.target_eq b y) g) := by
  apply Subtype.ext
  funext x
  change (θ (a*b) y x : k) * ((P.blockProduct a b (y*x) : k) * f.val (y*x) * g.val (y*x)) =
    (Γ y a b : k) * ((P.blockProduct (c y a) (c y b) x : k) *
      ((θ a y x : k) * f.val (y*x)) * ((θ b y x : k) * g.val (y*x)))
  have e := congrArg Units.val (P.blockProduct_translate h a b x y)
  simp only [Units.val_mul] at e
  linear_combination (f.val (y*x) * g.val (y*x)) * e

/-- The unit is fixed by all translations. -/
theorem translate_unit (x : G) (p : 1*x=x*1) :
    P.translate h x p (P.unitSection n) = P.unitSection n := by
  apply Subtype.ext
  funext y
  change (θ 1 x y : k) * (↑(P.γ 1 1)⁻¹ : k) = (↑(P.γ 1 1)⁻¹ : k)
  simp [doubleTheta,n.left,n.middle,n.right]

/-- The product of sections satisfies fg = g r_b(f) for g homogeneous of degree b. -/
theorem product_comm (f : P.transferFiber a) (g : P.transferFiber b) :
    P.sectionProduct h rfl f g = P.sectionProduct h (ConjugationAction.target_eq a b).symm g
      (P.translate h b (ConjugationAction.target_eq a b) f) := by
  apply Subtype.ext
  funext x
  change (P.blockProduct a b x : k) * f.val x * g.val x =
    (P.blockProduct b (c b a) x : k) * g.val x * ((θ a b x : k) * f.val (b*x))
  by_cases hb : P.active b x
  · rw [ConjugationAction.target_eq b x,f.property.2 x _ (P.le hb)]
    by_cases ha : P.active a x
    · rw [P.blockProduct_comm ha hb,Units.val_mul,Units.val_mul]
      ac_rfl
    · simp [f.property.1 _ ha]
  · simp [g.property.1 _ hb]

variable [Fintype G]
local notation "Z" => P.centerObject h n

/-- The unit η : 𝟙 → A in the center. -/
def centralUnit : 𝟙_ _ ⟶ Z :=
  homOfInvariant n (ObjectProperty.homMk (P.unitMap n)) (by
    intro x p
    change centralTransport (Z) x p ((P.unitMap n).app ⟨1⟩ (unitVector rfl)) =
      (P.unitMap n).app ⟨1⟩ (unitVector rfl)
    rw [P.unitMap_one,P.centerObject_transport,P.translate_unit])

/-- The product μ : A ⊗ A → A in the center. -/
def centralMul : Z ⊗ Z ⟶ Z :=
  homOfTransport (ObjectProperty.homMk (P.multiplication h)) (by
    intro s t y p v
    change (Vₚ ⊗ Vₚ).obj ⟨s⟩ at v
    induction v using convolution_induction Vₚ Vₚ s with
    | zero => erw [map_zero,map_zero,map_zero,map_zero]
    | add u v hu hv => erw [map_add,map_add,map_add,map_add,hu,hv]
    | pure a b e f g =>
      subst s
      have eq : t = c y a*c y b := (rightConjugation_target p).symm.trans (map_mul _ _ _)
      subst t
      have tens := centralTransport_tensor (Z) (Z) y (ConjugationAction.target_eq a y)
        (ConjugationAction.target_eq b y) p f g
      change (P.multiplication h).app _ (centralTransport (Z ⊗ Z) y p
        (pureTensor Vₚ Vₚ rfl f g)) = centralTransport (Z) y p
          ((P.multiplication h).app _ (pureTensor Vₚ Vₚ rfl f g))
      erw [tens,map_smul,P.multiplication_apply,P.multiplication_apply,
        P.centerObject_transport,P.centerObject_transport,P.centerObject_transport]
      exact (P.translate_product h y p f g).symm)

/-- The algebra A(H,F,γ,ε) has fibrewise product Γ_x(a,b)γ(aˣ,bˣ) and unit γ(1,1)⁻¹. -/
def algebra : Mon (Center (TwistedGradedVec ω h)) where
  X := Z
  mon := {
    one := P.centralUnit h n
    mul := P.centralMul h n
    one_mul := Center.ext _ _ (ObjectProperty.hom_ext (IsFinite k G) (P.left_unital h n))
    mul_one := Center.ext _ _ (ObjectProperty.hom_ext (IsFinite k G) (P.right_unital h n))
    mul_assoc := Center.ext _ _ (ObjectProperty.hom_ext (IsFinite k G) (P.associative h)) }

/-- Braided commutativity μ ∘ β = μ for the transferred algebra. -/
instance algebra_comm : IsCommMonObj (P.algebra h n).X where
  mul_comm := by
    apply Center.ext
    apply ObjectProperty.hom_ext (IsFinite k G)
    change ((Z).2.β (Z).1).hom.hom ≫ P.multiplication h = P.multiplication h
    apply homogeneousTensor_ext Vₚ Vₚ
    intro a b f g
    have eq := centralTransport_pure (Z) (Z).1 (ConjugationAction.target_eq a b) rfl f g
    erw [NatTrans.comp_app,ModuleCat.comp_apply,eq,P.centerObject_transport,
      P.multiplication_apply,P.multiplication_apply]
    exact (P.product_comm h f g).symm

local notation "I" => 𝟙_ (Center (TwistedGradedVec ω h))
local notation "e₁" => unitVector (k := k) (rfl : (1 : G) = 1)

/-- A central map 𝟙 → A gives a constant function on G/H in degree one. -/
theorem invariant_constant (f : (I) ⟶ Z) (x : G) :
    let v : P.transferFiber 1 := f.f.hom.app ⟨1⟩ e₁
    v.val x = v.val 1 := by
  let v : P.transferFiber 1 := f.f.hom.app ⟨1⟩ e₁
  have p : 1*x=x*1 := by simp
  have eq := map_centralTransport f x p e₁
  erw [centralTransport_unit n,P.centerObject_transport] at eq
  have e := congrArg (fun w : P.transferFiber 1 => w.val 1) eq.symm
  change (θ 1 x 1 : k) * v.val (x*1) = v.val 1 at e
  simpa only [doubleTheta,n.left,n.middle,n.right,one_mul,one_div,inv_one,
    Units.val_one,mul_one] using e

/-- Evaluation at 1 identifies Hom(𝟙,A) with k and computes connectedness. -/
def unitHomEquiv : ((I) ⟶ Z) ≃ₗ[k] k := by
  let ev : ((I) ⟶ Z) →ₗ[k] k := {
    toFun f := (show P.transferFiber 1 from f.f.hom.app ⟨1⟩ e₁).val 1
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  refine LinearEquiv.ofBijective ev ⟨?_,?_⟩
  · intro f g e
    apply fromUnit_ext
    apply Subtype.ext
    funext x
    exact (P.invariant_constant h n f x).trans (e.trans (P.invariant_constant h n g x).symm)
  · intro r
    have eu : ev (P.centralUnit h n) = (↑(P.γ 1 1)⁻¹ : k) := by
      change (show P.transferFiber 1 from (P.unitMap n).app ⟨1⟩ e₁).val 1 = _
      rw [P.unitMap_one]
      rfl
    refine ⟨(r * (P.γ 1 1 : k)) • P.centralUnit h n, ?_⟩
    rw [map_smul,eu,smul_eq_mul,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]

/-- The transferred algebra is connected, dim Hom(𝟙,A) = 1. -/
theorem connected : Module.finrank k ((I) ⟶ (P.algebra h n).X) = 1 :=
  (P.unitHomEquiv h n).finrank_eq.trans (Module.finrank_self k)

end CatLib.TwistedEtaleDatum
