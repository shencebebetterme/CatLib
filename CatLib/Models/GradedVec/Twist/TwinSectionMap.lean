/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:06:23 +08:00
-/
module

public import CatLib.GroupTheory.TwinBlocks
public import CatLib.Models.GradedVec.Twist.EtaleCover

/-! # Algebra maps from a pair of marked blocks

The section map sends f_a to y ↦ c(y⁻¹ay) θ_a(y,x) f_a(yx).
This realizes both elementary inclusions of *Twin Algebras*, Proposition II.11.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec
open scoped Classical MonObj
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    {P D : TwistedEtaleDatum ω} {a b x y t : G} {c : G → kˣ}
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local notation "rc" => rightConjugation
local notation "θ" => doubleTheta ω

theorem translate_at (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω)
    (p : a*t=t*b) (ht : t ∈ P.stabilizerAt x) (v : P.transferFiber a) :
    (P.translate h t p v).val x = (P.blockAction a t x : k) * v.val x := by
  change (θ a t x : k) * v.val (t*x) = _
  rw [show t*x=x*rc x t by simp [rightConjugation,mul_assoc],
    v.property.2 x (rc x t) ht,blockAction,Units.val_mul,mul_assoc]

namespace BlockEmbedding
variable (e : P.BlockEmbedding D x 1 c) (h : IsAssociatorCocycle ω)
    (n : IsNormalizedAssociator ω)

/-- Evaluation on the chosen source block, in the new basis. -/
def evaluate (P : TwistedEtaleDatum ω) (x : G) (c : G → kˣ) (a : G) :
    P.transferFiber a →ₗ[k] k where
  toFun v := (c a : k) * v.val x
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_left_comm _ _ _

include e n in
theorem evaluate_transport (p : a*t=t*b) (ht : t ∈ D.H) (v : P.transferFiber a) :
    evaluate P x c b (P.translate h t p v) =
      (D.transportCoeff t a : k) * evaluate P x c a v := by
  have ht' : t ∈ D.stabilizerAt 1 := by rwa [D.stabilizerAt_one]
  change (c b : k) * (P.translate h t p v).val x = _ * ((c a : k) * v.val x)
  rw [P.translate_at h p (e.stabilizer ht')]
  by_cases ha : P.active a x
  · have eq := e.action ha ht'
    rw [rightConjugation_target p,D.blockAction_identity n] at eq
    rw [← mul_assoc,← mul_assoc,mul_comm (c b : k),← Units.val_mul,eq,Units.val_mul,
      mul_comm (c a : k)]
  · simp [v.property.1 _ ha]

/-- The value at y comes from the evaluation of r_y(f) at x. -/
def value (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (x : G) (c : G → kˣ)
    (a y : G) : P.transferFiber a →ₗ[k] k :=
  (evaluate P x c _).comp (P.translate h y (ConjugationAction.target_eq a y))

theorem value_eq (p : a*t=t*b) (v : P.transferFiber a) :
    value P h x c a t v = evaluate P x c b (P.translate h t p v) := by
  have eq := rightConjugation_target p
  subst b
  rfl

theorem value_transport (t y : G) (p : a*t=t*b) (v : P.transferFiber a) :
    value P h x c b y (P.translate h t p v) =
      (θ a t y : k) * value P h x c a (t*y) v := by
  have q := ConjugationAction.target_eq b y
  have r : a*(t*y)=(t*y)*rc y b := by rw [← mul_assoc,p,mul_assoc,q,mul_assoc]
  rw [value_eq h q,value_eq h r,P.translate_comp h t y p q r,map_smul,smul_eq_mul]

include e n in
theorem value_transition (v : P.transferFiber a) (y t : G) (ht : t ∈ D.H) :
    value P h x c a (y*t) v = (D.transition a y t : k) * value P h x c a y v := by
  have p := ConjugationAction.target_eq a y
  have eq := value_transport (x := x) (c := c) h y t p v
  rw [value_eq h (ConjugationAction.target_eq (rc y a) t),e.evaluate_transport h n _ ht] at eq
  rw [transition,Units.val_div_eq_div_val]
  apply mul_left_cancel₀ (θ a y t).ne_zero
  rw [← eq,← mul_assoc,mul_div_cancel₀ _ (θ a y t).ne_zero]
  rfl

/-- Pullback of sections along yD.H ↦ yxP.H with the specified change of bases. -/
def sectionMap (e : P.BlockEmbedding D x 1 c) (h : IsAssociatorCocycle ω)
    (n : IsNormalizedAssociator ω) (a : G) : P.transferFiber a →ₗ[k] D.transferFiber a where
  toFun v := ⟨fun y => value P h x c a y v,by
    intro y hy
    have ha : ¬ P.active (rc y a) x :=
      fun ha => hy ((D.active_identity _).mp (e.support ha))
    let w := P.translate h y (ConjugationAction.target_eq a y) v
    change (c _ : k) * w.val x = 0
    rw [w.property.1 x ha,mul_zero],e.value_transition h n v⟩
  map_add' v w := Subtype.ext (funext fun y => (value P h x c a y).map_add v w)
  map_smul' s v := Subtype.ext (funext fun y => (value P h x c a y).map_smul s v)

theorem sectionMap_at_one (v : P.transferFiber a) :
    (e.sectionMap h n a v).val 1 = (c a : k) * v.val x := by
  change value P h x c a 1 v = _
  exact (value_eq (x := x) (c := c) h (show a*1=1*a by simp) v).trans
    (congrArg (evaluate P x c a) (P.translate_one h n v))

theorem sectionMap_unit : e.sectionMap h n 1 (P.unitSection n) = D.unitSection n := by
  have eq := e.product (P.active_one x) (P.active_one x)
  rw [one_mul,P.blockProduct_one_left n (P.active_one x),
    D.blockProduct_one_left n (D.active_one 1),mul_assoc,mul_comm (P.γ 1 1)] at eq
  have u := mul_left_cancel eq
  apply Subtype.ext
  funext y
  change value P h x c 1 y (P.unitSection n) = _
  rw [value_eq h (show 1*y=y*1 by simp),P.translate_unit h n]
  change (c 1 : k) * (↑(P.γ 1 1)⁻¹ : k) = (↑(D.γ 1 1)⁻¹ : k)
  rw [u,← Units.val_mul,mul_inv,mul_inv_cancel_left]

include e n in
theorem evaluate_mul (v : P.transferFiber a) (w : P.transferFiber b) :
    evaluate P x c (a*b) (P.sectionProduct h rfl v w) =
      (D.mulCoeff a b : k) * evaluate P x c a v * evaluate P x c b w := by
  change (c (a*b) : k) * ((P.blockProduct a b x : k) * v.val x * w.val x) =
    _ * ((c a : k) * v.val x) * ((c b : k) * w.val x)
  by_cases ha : P.active a x
  · by_cases hb : P.active b x
    · have eq := e.product ha hb
      rw [D.blockProduct_at_one n] at eq
      rw [← mul_assoc,← mul_assoc,mul_comm (c _ : k),← Units.val_mul,eq,
        Units.val_mul,Units.val_mul]
      ac_rfl
    · simp [w.property.1 _ hb]
  · simp [v.property.1 _ ha]

theorem sectionMap_mul (v : P.transferFiber a) (w : P.transferFiber b) :
    e.sectionMap h n (a*b) (P.sectionProduct h rfl v w) =
      D.sectionProduct h rfl (e.sectionMap h n a v) (e.sectionMap h n b w) := by
  apply Subtype.ext
  funext y
  change value P h x c (a*b) y (P.sectionProduct h rfl v w) =
    (D.blockProduct a b y : k) * value P h x c a y v * value P h x c b y w
  have p := ConjugationAction.target_eq a y
  have q := ConjugationAction.target_eq b y
  have r : (a*b)*y=y*(rc y a*rc y b) := by rw [mul_assoc,q,← mul_assoc,p,mul_assoc]
  rw [value_eq h r,P.translate_product h y r,map_smul,smul_eq_mul,e.evaluate_mul h n,
    value_eq h p,value_eq h q,blockProduct,Units.val_mul,mul_assoc,mul_assoc,mul_assoc]

variable [Fintype G]

/-- The central algebra morphism defined by the block and basis data. -/
def hom : P.algebra h n ⟶ D.algebra h n :=
  P.algebraHom h n D (e.sectionMap h n)
    (fun t p v => Subtype.ext (funext fun y => value_transport h t y p v))
    (e.sectionMap_unit h n) (e.sectionMap_mul h n)

end BlockEmbedding
end CatLib.TwistedEtaleDatum
