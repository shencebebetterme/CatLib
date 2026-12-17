/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:31:07 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.EtaleSections
public import CatLib.Models.GradedVec.Twist.Reindex

/-! # The product and unit of the transferred algebra

In a frame x the product is Γ_x(a,b)γ(x⁻¹ax,x⁻¹bx)f(x)g(x).
The transition identities descend this formula to sections and give
equivariance for the projective conjugation action.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec
open scoped Classical
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    {a b t : G}
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local notation "Vₚ" => P.diagram
local notation "D" => Discrete G ⥤ ModuleCat k

theorem active_product {x : G} (ha : P.active a x) (hb : P.active b x) :
    P.active (a*b) x := by
  rw [active,map_mul]
  exact P.F.mul_mem ha hb

/-- Pointwise multiplication with the coefficient Γ_x(a,b) γ(aˣ,bˣ). -/
def sectionProduct (p : a*b=t) (f : P.transferFiber a) (g : P.transferFiber b) :
    P.transferFiber t := by
  refine ⟨fun x => (P.blockProduct a b x : k) * f.val x * g.val x, ?_, ?_⟩
  · intro x hx
    dsimp only
    by_cases ha : P.active a x
    · have hb : ¬ P.active b x := fun hb => hx (p ▸ P.active_product ha hb)
      rw [g.property.1 x hb,mul_zero]
    · rw [f.property.1 x ha,mul_zero,zero_mul]
  · intro x u hu
    dsimp only
    rw [f.property.2 _ _ hu,g.property.2 _ _ hu]
    by_cases ha : P.active a x
    · by_cases hb : P.active b x
      · subst t
        have eq := congrArg Units.val (P.transition_product h ha hb hu)
        simp only [Units.val_mul] at eq
        linear_combination (f.val x * g.val x) * eq
      · simp [g.property.1 x hb]
    · simp [f.property.1 x ha]

/-- The product A_a × A_b → A_{ab} is k-bilinear. -/
def pairProduct (p : a*b=t) :
    P.transferFiber a →ₗ[k] P.transferFiber b →ₗ[k] P.transferFiber t where
  toFun f := {
    toFun := P.sectionProduct h p f
    map_add' := fun _ _ => Subtype.ext (funext fun _ => mul_add _ _ _)
    map_smul' := fun r _ => Subtype.ext (funext fun _ => mul_left_comm _ r _) }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    funext x
    change _ * (f.val x + g.val x) * z.val x = _ * f.val x * z.val x + _ * g.val x * z.val x
    rw [mul_add,add_mul]
  map_smul' := by
    intro r f
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    funext x
    change _ * (r * f.val x) * z.val x = r * (_ * f.val x * z.val x)
    rw [mul_left_comm _ r,mul_assoc]

/-- The graded multiplication μ : A ⊗ A → A. -/
def multiplication : Vₚ ⊗ Vₚ ⟶ Vₚ :=
  Discrete.natTrans fun ⟨_⟩ => convolutionDesc Vₚ Vₚ fun _ _ p =>
    ModuleCat.ofHom (TensorProduct.lift (P.pairProduct h p))

theorem multiplication_apply (p : a*b=t) (f : P.transferFiber a) (g : P.transferFiber b) :
    (P.multiplication h).app ⟨t⟩ (pureTensor Vₚ Vₚ p f g) = P.sectionProduct h p f g := by
  change convolutionDesc Vₚ Vₚ (V := (Vₚ).obj ⟨t⟩) (fun _ _ q =>
    ModuleCat.ofHom (TensorProduct.lift (P.pairProduct h q))) (pureTensor Vₚ Vₚ p f g) = _
  erw [desc_pure]
  rfl

/-- The unit is the constant section γ(1,1)⁻¹ in degree one. -/
def unitSection : P.transferFiber 1 := by
  refine ⟨fun _ => (↑(P.γ 1 1)⁻¹ : k), ?_, ?_⟩
  · intro x hx
    exact (hx (by simp [active])).elim
  · intro x t ht
    rw [P.transition_unit n x ht,Units.val_one,one_mul]

/-- The convolution unit maps to the constant unit section. -/
def unitMap : 𝟙_ D ⟶ Vₚ :=
  Discrete.natTrans fun ⟨g⟩ => if p : g = 1 then
    (unitFiberIso p).hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k ((Vₚ).obj ⟨g⟩)
      (p.symm ▸ P.unitSection n))
    else 0

theorem unitMap_one :
    (P.unitMap n).app ⟨1⟩ (unitVector (k := k) (rfl : (1 : G) = 1)) = P.unitSection n := by
  simp [unitMap,unitVector,Discrete.natTrans]
  change (unitFiberIso (rfl : (1 : G) = 1)).hom ((unitFiberIso rfl).inv (1 : k)) •
    P.unitSection n = P.unitSection n
  simp

/-- The equation (uv)w = ω(a,b,c) u(vw) for the graded convolution. -/
theorem associative :
    (P.multiplication h) ▷ Vₚ ≫ P.multiplication h =
      (twistAssociator ω Vₚ Vₚ Vₚ).hom ≫ Vₚ ◁ (P.multiplication h) ≫ P.multiplication h := by
  apply leftTriple_ext
  intro a b c f g l
  dsimp only
  simp only [NatTrans.comp_app, ModuleCat.comp_apply, whiskerRight_pureTensor,
    twistAssociator_hom_pureTensor, map_smul, whiskerLeft_pureTensor]
  erw [multiplication_apply,multiplication_apply,multiplication_apply,multiplication_apply]
  change P.transferFiber a at f
  change P.transferFiber b at g
  change P.transferFiber c at l
  apply Subtype.ext
  funext x
  change (P.blockProduct (a*b) c x : k) * ((P.blockProduct a b x : k) * f.val x * g.val x) *
    l.val x = (ω a b c : k) * ((P.blockProduct a (b*c) x : k) * f.val x *
      ((P.blockProduct b c x : k) * g.val x * l.val x))
  by_cases ha : P.active a x
  · by_cases hb : P.active b x
    · by_cases hc : P.active c x
      · have eq := congrArg Units.val (P.blockProduct_assoc h ha hb hc)
        simp only [Units.val_mul] at eq
        linear_combination (f.val x * g.val x * l.val x) * eq
      · simp [l.property.1 _ hc]
    · simp [g.property.1 _ hb]
  · simp [f.property.1 _ ha]

theorem left_unital :
    (P.unitMap n) ▷ Vₚ ≫ P.multiplication h = (twistLeftUnitor ω Vₚ).hom := by
  apply (cancel_epi (λ_ Vₚ).inv).mp
  rw [twistLeftUnitor,Iso.trans_hom,Iso.inv_hom_id_assoc]
  apply NatTrans.ext
  funext ⟨a⟩
  apply ConcreteCategory.hom_ext
  intro f
  simp only [NatTrans.comp_app,ModuleCat.comp_apply,
    convolutionLeftUnitor_inv_apply _ (rfl : (1 : G) = 1),whiskerRight_pureTensor,
    unitMap_one]
  erw [multiplication_apply]
  change P.transferFiber a at f
  apply Subtype.ext
  funext x
  change (P.blockProduct 1 a x : k) * (↑(P.γ 1 1)⁻¹ : k) * f.val x =
    (↑(ω 1 1 a)⁻¹ : k) * f.val x
  by_cases ha : P.active a x
  · rw [P.blockProduct_one_left n ha,← Units.val_mul,mul_inv_cancel,n.left,inv_one]
  · simp [f.property.1 _ ha]

theorem right_unital :
    Vₚ ◁ (P.unitMap n) ≫ P.multiplication h = (twistRightUnitor ω Vₚ).hom := by
  apply (cancel_epi (ρ_ Vₚ).inv).mp
  rw [twistRightUnitor,Iso.trans_hom,Iso.inv_hom_id_assoc]
  apply NatTrans.ext
  funext ⟨a⟩
  apply ConcreteCategory.hom_ext
  intro f
  simp only [NatTrans.comp_app,ModuleCat.comp_apply,
    convolutionRightUnitor_inv_apply _ (rfl : (1 : G) = 1),whiskerLeft_pureTensor,
    unitMap_one]
  erw [multiplication_apply]
  change P.transferFiber a at f
  apply Subtype.ext
  funext x
  change (P.blockProduct a 1 x : k) * f.val x * (↑(P.γ 1 1)⁻¹ : k) =
    (ω a 1 1 : k) * f.val x
  by_cases ha : P.active a x
  · rw [P.blockProduct_one_right n ha,mul_right_comm,← Units.val_mul,mul_inv_cancel,n.right]
  · simp [f.property.1 _ ha]

end CatLib.TwistedEtaleDatum
