/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:35:41 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.SubgroupAlgebra
public import CatLib.Models.GradedVec.TensorLineVectors

/-! # Recovering the multiplication cochain of a subgroup algebra

On a graded space with one line in each degree of H, a multiplication is
determined by its coefficients p(a,b) on basis vectors. Twisted associativity
is precisely the scalar relation p(a,b)p(ab,c) = ω(a,b,c)p(b,c)p(a,bc).
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.SubgroupAlgebra
open CategoryTheory MonoidalCategory
open scoped Classical
universe u
variable {k G : Type u} [Field k] [Group G] (H : Subgroup G) (finite : (H : Set G).Finite)
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local notation "Vₕ" => ObjectProperty.FullSubcategory.obj (supportedLines k (H : Set G) finite)

/-- The vector e_a takes the value 1 at the unique witness a ∈ H. -/
def basisVector (a : H) : (Vₕ).obj ⟨a.val⟩ := fun _ => 1

/-- Every homogeneous vector of degree a in H is its coordinate times e_a. -/
theorem eq_smul_basisVector (a : H) (x : (Vₕ).obj ⟨a.val⟩) :
    x = x ⟨a.property⟩ • basisVector H finite a := by
  funext v
  change _ = _ * 1
  simp

variable (m : (supportedLines k (H : Set G) finite).obj ⊗ (supportedLines k (H : Set G) finite).obj ⟶
  (supportedLines k (H : Set G) finite).obj)

/-- The coefficient p(a,b) of e_{ab} in the image of e_a ⊗ e_b. -/
def coefficient (a b : H) : k :=
  m.app ⟨a.val*b.val⟩ (pureTensor Vₕ Vₕ rfl (basisVector H finite a) (basisVector H finite b))
    ⟨H.mul_mem a.property b.property⟩

/-- A map out of the convolution is determined on every supporting degree by p(a,b). -/
theorem apply_eq_coefficient {a b t : G} (ha : a ∈ H) (hb : b ∈ H) (p : a*b = t)
    (x : (Vₕ).obj ⟨a⟩) (y : (Vₕ).obj ⟨b⟩) (v : PLift (t ∈ H)) :
    m.app ⟨t⟩ (pureTensor Vₕ Vₕ p x y) v =
      coefficient H finite m ⟨a,ha⟩ ⟨b,hb⟩ * x ⟨ha⟩ * y ⟨hb⟩ := by
  subst t
  conv_lhs => rw [eq_smul_basisVector H finite ⟨a,ha⟩ x, eq_smul_basisVector H finite ⟨b,hb⟩ y]
  simp only [pureTensor_smul_left, pureTensor_smul_right, map_smul]
  change _ * (_ * coefficient H finite m ⟨a,ha⟩ ⟨b,hb⟩) = _
  ac_rfl

/-- Include the basis line in degree a into the direct sum over H. -/
def basisInclusion (a : H) : line k a.val ⟶ supportedLines k (H : Set G) finite :=
  fromLine (basisVector H finite a)

theorem basisInclusion_ne_zero (a : H) : basisInclusion (k := k) H finite a ≠ 0 := by
  intro eq
  have v := congrArg (fun f : line k a.val ⟶ supportedLines k (H : Set G) finite =>
    f.hom.app ⟨a.val⟩ (lineVector a.val) ⟨a.property⟩) eq
  change (fromLine (basisVector H finite a)).hom.app ⟨a.val⟩ (lineVector a.val) ⟨a.property⟩ = 0 at v
  rw [fromLine_vector] at v
  exact one_ne_zero (show (1 : k) = 0 from v)

/-- A zero structure coefficient forces the whole product map k_a ⊗ k_b → A to vanish. -/
theorem basis_product_zero (a b : H) (z : coefficient H finite m a b = 0) :
    (basisInclusion H finite a ⊗ₘ basisInclusion H finite b) ≫ ObjectProperty.homMk
      (P := IsFinite k G) (X := supportedLines k (H : Set G) finite ⊗ supportedLines k (H : Set G) finite)
      (Y := supportedLines k (H : Set G) finite) m = 0 := by
  apply tensorLine_hom_ext
  let t := pureTensor (line k a.val).obj (line k b.val).obj rfl (lineVector a.val) (lineVector b.val)
  change m.app _ (((basisInclusion H finite a).hom ⊗ₘ (basisInclusion H finite b).hom).app _ t) = 0
  funext v
  simp only [t, tensorHom_pureTensor, basisInclusion, fromLine_vector]
  exact z

variable {ω : G → G → G → kˣ}

/-- Reading the algebra associativity diagram on e_a,e_b,e_c gives the scalar
associativity equation, including when some coefficients vanish. -/
theorem coefficient_assoc
    (assoc : m ▷ (Vₕ) ≫ m = (twistAssociator ω Vₕ Vₕ Vₕ).hom ≫ (Vₕ) ◁ m ≫ m)
    (a b c : H) : coefficient H finite m a b * coefficient H finite m (a*b) c =
      (ω a b c : k) * (coefficient H finite m b c * coefficient H finite m a (b*c)) := by
  let x := basisVector (k := k) H finite a
  let y := basisVector (k := k) H finite b
  let z := basisVector (k := k) H finite c
  let t := pureTensor (Vₕ ⊗ Vₕ) Vₕ rfl (pureTensor Vₕ Vₕ rfl x y) z
  have eq := congrArg (fun f : (Vₕ ⊗ Vₕ) ⊗ Vₕ ⟶ Vₕ => f.app ⟨a.val*b.val*c.val⟩ t
    ⟨H.mul_mem (H.mul_mem a.property b.property) c.property⟩) assoc
  simp only [t, NatTrans.comp_app, ModuleCat.comp_apply, whiskerRight_pureTensor,
    twistAssociator_hom_pureTensor, map_smul, whiskerLeft_pureTensor] at eq
  change _ = (ω a b c : k) * _ at eq
  rw [apply_eq_coefficient H finite m (H.mul_mem a.property b.property) c.property,
    apply_eq_coefficient H finite m a.property b.property,
    apply_eq_coefficient H finite m a.property (H.mul_mem b.property c.property),
    apply_eq_coefficient H finite m b.property c.property] at eq
  change coefficient H finite m a b * coefficient H finite m ⟨a.val*b.val, _⟩ c =
    (ω a b c : k) * (coefficient H finite m b c * coefficient H finite m a ⟨b.val*c.val, _⟩)
  simpa [x, y, z, basisVector, mul_comm, mul_left_comm, mul_assoc] using eq

/-- Nonvanishing of every p(a,b) promotes the multiplication coefficients to
a unit-valued trivialization dψ = (ω|H)⁻¹. -/
theorem coefficient_isCochain
    (assoc : m ▷ (Vₕ) ≫ m = (twistAssociator ω Vₕ Vₕ Vₕ).hom ≫ (Vₕ) ◁ m ≫ m)
    (nz : ∀ a b, coefficient H finite m a b ≠ 0) :
    IsSubgroupAlgebraCochain ω H (fun a b => Units.mk0 _ (nz a b)) := by
  intro a b c
  exact Units.ext (coefficient_assoc H finite m assoc a b c)

/-- The array of structure coefficients recovers the graded multiplication map. -/
theorem multiplication_eq_of_coefficients (ψ : H → H → kˣ)
    (h : ∀ a b, coefficient H finite m a b = (ψ a b : k)) :
    m = multiplication H finite ψ := by
  apply homogeneousTensor_ext
  intro a b x y
  by_cases ha : a ∈ H
  · by_cases hb : b ∈ H
    · funext v
      rw [multiplication_apply H finite ψ ha hb, apply_eq_coefficient H finite m ha hb, h]
    · simp [off_zero H finite hb y]
  · simp [off_zero H finite ha x]

/-- On ⨁_{h∈H} k_h an algebra with nonzero products of basis elements is precisely
the algebra of its coefficient cochain. The unit follows from uniqueness for a fixed multiplication. -/
theorem exists_cochain_of_algebra (hω : IsAssociatorCocycle ω)
    (B : MonObj (show TwistedGradedVec ω hω from supportedLines k (H : Set G) finite))
    (nz : ∀ a b : H, coefficient H finite B.mul.hom a b ≠ 0) :
    ∃ (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ), B = (algebra H finite ψ hψ hω).mon := by
  let ψ (a b : H) := Units.mk0 (coefficient H finite B.mul.hom a b) (nz a b)
  let X : TwistedGradedVec ω hω := supportedLines k (H : Set G) finite
  have assoc := congrArg (fun f : (X ⊗ X) ⊗ X ⟶ X => f.hom) B.mul_assoc
  have hψ := coefficient_isCochain H finite B.mul.hom (ω := ω) assoc nz
  refine ⟨ψ, hψ, MonObj.ext _ _ ?_⟩
  exact ObjectProperty.hom_ext (IsFinite k G) (multiplication_eq_of_coefficients H finite B.mul.hom ψ (fun _ _ => rfl))

end CatLib.GradedVec.SubgroupAlgebra
