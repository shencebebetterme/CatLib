/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:30:21 +08:00
-/
module

public import CatLib.GroupTheory.SubgroupAlgebraCochain
public import CatLib.Models.GradedVec.SupportedLines
public import CatLib.Models.GradedVec.Twist.Gauge
public import CatLib.Models.GradedVec.UnitVectors
public import Mathlib.CategoryTheory.Monoidal.Mon

/-! # Twisted subgroup algebras in Vec_G^ω

For H ≤ G and dψ = (ω|H)⁻¹, the algebra supported on H has multiplication
e_a e_b = ψ(a,b)e_{ab}. For unnormalized cochains its unit vector is
ψ(1,1)⁻¹ e_1. See Ostrik, *Module categories over the Drinfeld double of a
finite group*, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib

namespace GradedVec.SubgroupAlgebra
open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct Classical
universe u
variable {k G : Type u} [Field k] [Group G] (H : Subgroup G) (finite : (H : Set G).Finite)
  (ψ : H → H → kˣ)
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local notation "D" => Discrete G ⥤ ModuleCat k
local notation "Vₕ" => ObjectProperty.FullSubcategory.obj (supportedLines k (H : Set G) finite)

/-- The product on homogeneous components is bilinear in the two input vectors. -/
def pairProduct {a b t : G} (ha : a ∈ H) (hb : b ∈ H) :
    (PLift (a ∈ H) → k) →ₗ[k] (PLift (b ∈ H) → k) →ₗ[k] (PLift (t ∈ H) → k) where
  toFun x := {
    toFun := fun y _ => (ψ ⟨a,ha⟩ ⟨b,hb⟩ : k) * x ⟨ha⟩ * y ⟨hb⟩
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp [mul_left_comm, mul_comm, mul_assoc] }
  map_add' := by intros; ext; simp [mul_add, add_mul]
  map_smul' := by intros; ext; simp [mul_left_comm, mul_comm, mul_assoc]

/-- Multiplication on the summand of degrees (a,b) in the convolution. -/
def pairMap (a b t : G) : (Vₕ).obj ⟨a⟩ ⊗ (Vₕ).obj ⟨b⟩ ⟶ (Vₕ).obj ⟨t⟩ :=
  if ha : a ∈ H then
    if hb : b ∈ H then ModuleCat.ofHom (TensorProduct.lift (pairProduct H ψ (t := t) ha hb))
    else 0
  else 0

/-- The graded product is descended from all homogeneous products at once. -/
def multiplication : (Vₕ) ⊗ (Vₕ) ⟶ (Vₕ) :=
  Discrete.natTrans fun ⟨t⟩ => convolutionDesc (Vₕ) (Vₕ) fun a b _ => pairMap H finite ψ a b t

/-- On the supporting degrees, (xy)_{ab} = ψ(a,b) x_a y_b. -/
theorem multiplication_apply {a b t : G} (ha : a ∈ H) (hb : b ∈ H) (p : a*b = t)
    (x : (Vₕ).obj ⟨a⟩) (y : (Vₕ).obj ⟨b⟩) (v : PLift (t ∈ H)) :
    (multiplication H finite ψ |>.app ⟨t⟩) (pureTensor (Vₕ) (Vₕ) p x y) v =
      (ψ ⟨a,ha⟩ ⟨b,hb⟩ : k) * x ⟨ha⟩ * y ⟨hb⟩ := by
  change convolutionDesc (Vₕ) (Vₕ) (V := (Vₕ).obj ⟨t⟩) (fun a b _ => pairMap H finite ψ a b t) (pureTensor (Vₕ) (Vₕ) p x y) v = _
  rw [desc_pure]
  simp [pairMap, ha, hb, pairProduct]
  rfl

/-- Off the subgroup the whole homogeneous component is zero. -/
theorem off_zero {a : G} (ha : a ∉ H) (x : (Vₕ).obj ⟨a⟩) : x = 0 := by
  funext t
  exact (ha t.down).elim

/-- The unit morphism sends the tensor-unit vector to ψ(1,1)⁻¹e₁. -/
def unitMap : 𝟙_ D ⟶ Vₕ :=
  Discrete.natTrans fun ⟨g⟩ => if p : g = 1 then
    (unitFiberIso p).hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k ((Vₕ).obj ⟨g⟩)
      (fun _ => (↑(ψ 1 1)⁻¹ : k)))
    else 0

theorem unitMap_one (v : PLift ((1 : G) ∈ H)) :
    (unitMap H finite ψ).app ⟨1⟩ (unitVector (k := k) (rfl : (1 : G) = 1)) v = (↑(ψ 1 1)⁻¹ : k) := by
  simp [unitMap, unitVector, Discrete.natTrans]
  change (unitFiberIso (rfl : (1 : G) = 1)).hom ((unitFiberIso rfl).inv (1 : k)) * _ = _
  simp

variable {ω : G → G → G → kˣ} (hψ : IsSubgroupAlgebraCochain ω H ψ)
include hψ in
/-- On three homogeneous vectors the algebra associativity diagram reduces to dψ = (ω|H)⁻¹. -/
theorem associative :
    (multiplication H finite ψ) ▷ (Vₕ) ≫ multiplication H finite ψ =
      (twistAssociator ω (Vₕ) (Vₕ) (Vₕ)).hom ≫ (Vₕ) ◁ (multiplication H finite ψ) ≫ multiplication H finite ψ := by
  apply leftTriple_ext
  intro a b c x y z
  by_cases ha : a ∈ H
  · by_cases hb : b ∈ H
    · by_cases hc : c ∈ H
      · dsimp only
        simp only [NatTrans.comp_app, ModuleCat.comp_apply, whiskerRight_pureTensor,
          twistAssociator_hom_pureTensor, map_smul, whiskerLeft_pureTensor]
        funext v
        change _ = (ω a b c : k) * _
        rw [multiplication_apply H finite ψ (H.mul_mem ha hb) hc,
          multiplication_apply H finite ψ ha hb,
          multiplication_apply H finite ψ ha (H.mul_mem hb hc),
          multiplication_apply H finite ψ hb hc]
        have eq := congrArg Units.val (hψ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩)
        simp only [Units.val_mul] at eq
        linear_combination (x ⟨ha⟩ * y ⟨hb⟩ * z ⟨hc⟩) * eq
      · simp [off_zero H finite hc z]
    · simp [off_zero H finite hb y]
  · simp [off_zero H finite ha x]

include hψ in
/-- The unit on the left acts by ω(1,1,g)⁻¹, the left unitor of the twist. -/
theorem left_unital :
    (unitMap H finite ψ) ▷ (Vₕ) ≫ multiplication H finite ψ = (twistLeftUnitor ω (Vₕ)).hom := by
  apply (cancel_epi (λ_ (Vₕ)).inv).mp
  rw [twistLeftUnitor, Iso.trans_hom, Iso.inv_hom_id_assoc]
  apply NatTrans.ext
  funext ⟨g⟩
  apply ModuleCat.hom_ext
  ext x
  funext v
  simp only [NatTrans.comp_app, ModuleCat.comp_apply, convolutionLeftUnitor_inv_apply _ (rfl : (1 : G) = 1),
    whiskerRight_pureTensor]
  rw [multiplication_apply H finite ψ H.one_mem v.down, unitMap_one]
  have eq := congrArg Units.val (hψ.left_unit ⟨g,v.down⟩)
  change _ = (↑(ω 1 1 g)⁻¹ : k) * x v
  simp only [Units.val_mul] at eq
  rw [← eq]
  ac_rfl

include hψ in
/-- The unit on the right acts by ω(g,1,1), the right unitor of the twist. -/
theorem right_unital :
    (Vₕ) ◁ (unitMap H finite ψ) ≫ multiplication H finite ψ = (twistRightUnitor ω (Vₕ)).hom := by
  apply (cancel_epi (ρ_ (Vₕ)).inv).mp
  rw [twistRightUnitor, Iso.trans_hom, Iso.inv_hom_id_assoc]
  apply NatTrans.ext
  funext ⟨g⟩
  apply ModuleCat.hom_ext
  ext x
  funext v
  simp only [NatTrans.comp_app, ModuleCat.comp_apply, convolutionRightUnitor_inv_apply _ (rfl : (1 : G) = 1),
    whiskerLeft_pureTensor]
  rw [multiplication_apply H finite ψ v.down H.one_mem, unitMap_one]
  have eq := congrArg Units.val (hψ.right_unit ⟨g,v.down⟩)
  change _ = (ω g 1 1 : k) * x v
  simp only [Units.val_mul] at eq
  rw [← eq]
  ac_rfl

/-- The algebra k_ψ[H] in Vec_G^ω, with e_a e_b = ψ(a,b)e_{ab}. -/
def algebra (hω : IsAssociatorCocycle ω) : Mon (TwistedGradedVec ω hω) where
  X := supportedLines k (H : Set G) finite
  mon := {
    one := ObjectProperty.homMk (unitMap H finite ψ)
    mul := ObjectProperty.homMk (multiplication H finite ψ)
    one_mul := ObjectProperty.hom_ext (IsFinite k G) (left_unital H finite ψ hψ)
    mul_one := ObjectProperty.hom_ext (IsFinite k G) (right_unital H finite ψ hψ)
    mul_assoc := ObjectProperty.hom_ext (IsFinite k G) (associative H finite ψ hψ) }

end GradedVec.SubgroupAlgebra
end CatLib
