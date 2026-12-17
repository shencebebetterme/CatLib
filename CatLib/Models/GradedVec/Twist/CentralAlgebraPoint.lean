/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:44:10 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.CentralUnit
public import CatLib.Models.GradedVec.Twist.ConjugationTensor
public import CatLib.GroupTheory.EtaleTransfer
public import Mathlib.CategoryTheory.Monoidal.Mon

/-! # Homogeneous products and graded points

For L in Z(Vec_G^ω), a map U(L) → k_ψ[K] gives scalar coordinates χ_a
on the fibres of L. The product law is χ_{ab}(uv) = ψ(a,b)χ_a(u)χ_b(v).
Its nonzero degrees form a subgroup F and the restriction of ψ to F
trivializes the associator. These facts only use associativity of L.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec
open scoped Classical MonObj
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} (L : Center (TwistedGradedVec ω h)) [MonObj L]
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local notation "Vₗ" => ObjectProperty.FullSubcategory.obj (Sigma.fst L)

/-- The degree-a vector space L_a of a central object. -/
abbrev fiber (a : G) := (Vₗ).obj ⟨a⟩

/-- The homogeneous unit u ∈ L₁. -/
def unitElement : fiber L 1 :=
  η[L].f.hom.app ⟨1⟩ (unitVector (k := k) (rfl : (1 : G) = 1))

/-- The homogeneous multiplication L_a × L_b → L_t for ab = t. -/
def gradedMul {a b t : G} (p : a*b=t) (v : fiber L a) (w : fiber L b) : fiber L t :=
  μ[L].f.hom.app ⟨t⟩ (pureTensor Vₗ Vₗ p v w)

variable {a b d t : G}

theorem gradedMul_assoc (v : fiber L a) (w : fiber L b) (z : fiber L d) :
    gradedMul L rfl (gradedMul L rfl v w) z =
      (ω a b d : k) • gradedMul L (mul_assoc a b d).symm v (gradedMul L rfl w z) := by
  let u := pureTensor (Vₗ ⊗ Vₗ) Vₗ rfl (pureTensor Vₗ Vₗ rfl v w) z
  have eq := congrArg (fun m : (L ⊗ L) ⊗ L ⟶ L => m.f.hom.app ⟨a*b*d⟩ u)
    (MonObj.mul_assoc L)
  let m : Vₗ ⊗ Vₗ ⟶ Vₗ := μ[L].f.hom
  change m.app _ ((m ▷ Vₗ).app _ u) =
    m.app _ ((Vₗ ◁ m).app _ ((twistAssociator ω Vₗ Vₗ Vₗ).hom.app _ u)) at eq
  simp only [u,whiskerRight_pureTensor,twistAssociator_hom_pureTensor,
    map_smul,whiskerLeft_pureTensor] at eq
  exact eq

/-- Braided commutativity in coordinates reads uv = v r_b(u) for v ∈ L_b. -/
theorem gradedMul_comm [IsCommMonObj L] (p : a*b=b*d) (v : fiber L a) (w : fiber L b) :
    gradedMul L rfl v w = gradedMul L p.symm w (centralTransport L b p v) := by
  have eq := congrArg (fun m : L ⊗ L ⟶ L => m.f.hom.app ⟨a*b⟩ (pureTensor Vₗ Vₗ rfl v w))
    (IsCommMonObj.mul_comm L)
  change μ[L].f.hom.app _ ((L.2.β L.1).hom.hom.app _ (pureTensor Vₗ Vₗ rfl v w)) = _ at eq
  rw [centralTransport_pure L L.1 p] at eq
  exact eq.symm

/-- The product is equivariant with the Γ-corrected diagonal action. -/
theorem transport_gradedMul {e t' : G} (x : G) (p : a*x=x*d) (q : b*x=x*e)
    (s : t*x=x*t') (m : a*b=t) (m' : d*e=t') (v : fiber L a) (w : fiber L b) :
    centralTransport L x s (gradedMul L m v w) =
      (conjugationCochain ω x a b : kˣ).val •
        gradedMul L m' (centralTransport L x p v) (centralTransport L x q w) := by
  subst t
  subst t'
  have eq := map_centralTransport μ[L] x s (pureTensor Vₗ Vₗ rfl v w)
  erw [centralTransport_tensor L L x p q s,map_smul] at eq
  exact eq.symm

omit [MonObj L] in
/-- Transport through the identity is the identity for normalized ω. -/
theorem transport_one (n : IsNormalizedAssociator ω) (p : a*1=1*a) (v : fiber L a) :
    centralTransport L 1 p v = v := by
  apply (centralTransport L 1 p).injective
  have eq := centralTransport_comp L 1 1 p p v (by simp)
  simpa [doubleTheta,n.middle,n.right] using eq

/-- A graded point records the homogeneous coefficients of a map to a
twisted group algebra. The weight away from the support is immaterial. -/
structure GradedPoint where
  /-- The linear functional χ_a on each homogeneous component. -/
  eval (a : G) : fiber L a →ₗ[k] k
  /-- The coefficient γ(a,b) in the target multiplication. -/
  weight : G → G → kˣ
  /-- The value on the unit is γ(1,1)⁻¹. -/
  unit : eval 1 (unitElement L) = (↑(weight 1 1)⁻¹ : k)
  /-- Left and right multiplication by the degree-one basis vector agree. -/
  unit_symm (a : G) : weight 1 a = weight a 1
  /-- Evaluation of a homogeneous product. -/
  mul {a b t : G} (p : a*b=t) (v : fiber L a) (w : fiber L b) :
    eval t (gradedMul L p v w) = (weight a b : k) * eval a v * eval b w

namespace GradedPoint
variable {L} (B : GradedPoint L)

/-- The degrees where χ_a is nonzero are closed under multiplication. -/
def supportMonoid : Submonoid G where
  carrier := {a | ∃ v, B.eval a v ≠ 0}
  one_mem' := ⟨unitElement L,by rw [B.unit]; exact Units.ne_zero _⟩
  mul_mem' := by
    rintro a b ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨gradedMul L rfl v w,by
      rw [B.mul]; exact mul_ne_zero (mul_ne_zero (B.weight _ _).ne_zero hv) hw⟩

variable [Finite G]

/-- The support F = {a | χ_a ≠ 0}, a subgroup by finiteness. -/
def support : Subgroup G where
  toSubmonoid := B.supportMonoid
  inv_mem' := by
    intro a ha
    change a⁻¹ ∈ B.supportMonoid
    rw [← one_mul a⁻¹,← pow_one a,← pow_orderOf_eq_one a,← pow_sub a (orderOf_pos a)]
    exact pow_mem ha _

theorem mem_support : a ∈ B.support ↔ ∃ v, B.eval a v ≠ 0 := Iff.rfl

theorem exists_one (ha : a ∈ B.support) : ∃ v, B.eval a v = 1 := by
  obtain ⟨v,hv⟩ := B.mem_support.mp ha
  exact ⟨(B.eval a v)⁻¹ • v,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]⟩

/-- Associativity on three vectors of value one gives dγ = (ω|F)⁻¹. -/
theorem cochain : IsSubgroupAlgebraCochain ω B.support (fun a b => B.weight a b) := by
  intro a b d
  obtain ⟨v,hv⟩ := B.exists_one a.property
  obtain ⟨w,hw⟩ := B.exists_one b.property
  obtain ⟨z,hz⟩ := B.exists_one d.property
  have eq := congrArg (B.eval _) (gradedMul_assoc L v w z)
  rw [B.mul,B.mul,map_smul,B.mul,B.mul,hv,hw,hz,smul_eq_mul] at eq
  simp only [mul_one] at eq
  apply Units.ext
  rw [mul_comm (B.weight _ _ : k) (B.weight a b : k),
    mul_comm (B.weight _ _ : k) (B.weight b d : k)] at eq
  exact eq

end GradedPoint
end CatLib.TwistedGradedVec
