/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:42:55 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistedDoubleQuasiBialgebra
public import CatLib.GroupTheory.AssociatorAntipode
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The DPR antipode

The antipode sends E(g,x) to σ(g,x) E(x⁻¹g⁻¹x,x⁻¹). It is an algebra map
to the opposite double. The evaluation element is 1 and the coevaluation
element has eigenvalue ω(g,g⁻¹,g) on flux g.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open TensorProduct MulOpposite
open scoped BigOperators Classical
variable {G k : Type*} [Group G] [Fintype G] [Field k] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "D" => Algebra h n
local notation "E" => basis h n
local notation "σ" => antipodeScalar ω

omit [Fintype G] in
private theorem undo (x g : G) : rightConjugation x⁻¹ (rightConjugation x g) = g := by
  simp [rightConjugation,mul_assoc]

omit [Fintype G] in
private theorem twice (x y g : G) : rightConjugation y (rightConjugation x g) =
    rightConjugation (x*y) g := by simp [rightConjugation,mul_assoc]

/-- The image of a homogeneous basis arrow under S, viewed in the opposite algebra. -/
def antipodeBasis (i : G × G) : Dᵐᵒᵖ :=
  op (((σ i.1 i.2 : kˣ) : k) • E (rightConjugation i.2 i.1⁻¹,i.2⁻¹))

/-- The antipode permutes the identity arrows by inversion of their flux. -/
theorem antipodeBasis_one : ∑ g : G, antipodeBasis h n (g,1) = 1 := by
  apply MulOpposite.unop_injective
  simp only [Finset.unop_sum, antipodeBasis, unop_op, antipodeScalar_one n,
    Units.val_one, one_smul, inv_one, unop_one]
  simpa [rightConjugation] using (Equiv.sum_comp (Equiv.inv G) (fun g => E (g,1))).trans (sum_basis_one h n)

/-- The assignment S on basis elements respects multiplication into the opposite algebra. -/
theorem antipodeBasis_mul (i j : G × G) :
    antipodeBasis h n i * antipodeBasis h n j = if action G i.2⁻¹ i.1 = j.1 then
      ((doubleTheta ω i.1 i.2 j.2 : kˣ) : k) • antipodeBasis h n (i.1,i.2*j.2) else 0 := by
  obtain ⟨g,x⟩ := i
  obtain ⟨t,y⟩ := j
  change _ = if rightConjugation x g = t then _ else _
  by_cases eq : rightConjugation x g = t
  · subst t
    apply MulOpposite.unop_injective
    simp only [antipodeBasis, unop_mul, unop_op, eq_self, ite_true, unop_smul,
      smul_mul_assoc, mul_smul_comm, basis_mul, undo, (rightConjugation x).map_inv,
      mul_inv_rev, smul_smul]
    rw [← (rightConjugation x).map_inv g, twice]
    have e := congrArg Units.val (antipodeScalar_mul h n g x y)
    simp only [Units.val_mul] at e
    congr 1
    simpa only [mul_comm,mul_left_comm,mul_assoc] using e.symm
  · have ne : t⁻¹ ≠ rightConjugation x g⁻¹ := by
      simpa only [(rightConjugation x).map_inv, ne_eq, inv_inj] using (Ne.symm eq)
    apply MulOpposite.unop_injective
    simp only [antipodeBasis, unop_mul, unop_op, eq, ite_false, unop_zero,
      smul_mul_assoc, mul_smul_comm, basis_mul, undo, ne, smul_zero]

/-- The antipode is the linear algebra antihomomorphism S(E(g,x)) = σ(g,x)E((g⁻¹)^x,x⁻¹). -/
def antipode : D →ₐ[k] Dᵐᵒᵖ :=
  TwistedActionAlgebra.lift (thetaCocycle h n) (antipodeBasis h n)
    (antipodeBasis_one h n) (antipodeBasis_mul h n)

/-- Coefficient formula for the antipode evaluated on any arrow of the double. -/
theorem antipode_basis (g x : G) : (antipode h n (E (g,x))).unop =
    ((σ g x : kˣ) : k) • E (rightConjugation x g⁻¹,x⁻¹) :=
  congrArg MulOpposite.unop (TwistedActionAlgebra.lift_basis (thetaCocycle h n)
    (antipodeBasis h n) (antipodeBasis_one h n) (antipodeBasis_mul h n) (g,x))

local notation "S" => QuasiBialgebra.unopAntipode (k := k) (H := D) (antipode h n)
local notation "P" => (fun g : G => E (g,1))
local notation "γ" => conjugationCochain ω

/-- As a linear map on D, S sends a basis vector to a unit multiple of the reversed arrow. -/
theorem antipodeLinear_basis (g x : G) : S (E (g,x)) =
    ((σ g x : kˣ) : k) • E (rightConjugation x g⁻¹,x⁻¹) := antipode_basis h n g x

/-- On the diagonal algebra the antipode pulls functions back along g ↦ g⁻¹. -/
theorem antipode_projection (g : G) : S (P g) = P g⁻¹ := by
  simp [antipodeLinear_basis, antipodeScalar_one n, rightConjugation]

/-- The normalized antipode is bijective since its arrow permutation is an involution
and every coefficient σ(g,x) is a unit. -/
theorem antipode_bijective : Function.Bijective (antipode h n) := by
  let : FiniteDimensional k D := Module.Finite.of_basis (basis h n)
  let L : D →ₗ[k] D := S
  have surj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← (basis h n).span_eq, Submodule.span_le]
    rintro _ ⟨⟨g,x⟩,rfl⟩
    let a := rightConjugation x g⁻¹
    refine ⟨(↑((σ a x⁻¹)⁻¹) : k) • E (a,x⁻¹), ?_⟩
    change S _ = _
    rw [map_smul, antipodeLinear_basis, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul, inv_inv]
    have eq : a⁻¹ = rightConjugation x g := by simp only [a,(rightConjugation x).map_inv,inv_inv]
    rw [eq,undo]
  have bij : Function.Bijective L := ⟨(LinearMap.injective_iff_surjective (K := k) (V := ↥D) (f := L)).mpr surj,surj⟩
  exact (MulOpposite.opLinearEquiv k (M := ↥D)).bijective.comp bij

/-- Multiplying S(E(a,x)) by E(b,x) pairs opposite fluxes. The coefficient at b = a⁻¹
is γ_x(a,a⁻¹)⁻¹, which cancels the evaluation coproduct coefficient. -/
theorem antipode_mul_basis (a b x : G) : S (E (a,x)) * E (b,x) =
    if a⁻¹ = b then (↑((γ x a a⁻¹)⁻¹) : k) • P (rightConjugation x a⁻¹) else 0 := by
  rw [antipodeLinear_basis, smul_mul_assoc, basis_mul, undo]
  split
  · rw [inv_mul_cancel, doubleTheta_reverse h n, smul_smul, ← Units.val_mul]
    congr 2
    simp [antipodeScalar, mul_comm]
  · exact smul_zero _

/-- The reversed product E(a,x) S(E(b,x)) is supported on a = b⁻¹. -/
theorem basis_mul_antipode (a b x : G) : E (a,x) * S (E (b,x)) =
    if a = b⁻¹ then (↑((γ x b b⁻¹)⁻¹) : k) • P a else 0 := by
  rw [antipodeLinear_basis, mul_smul_comm, basis_mul]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  split
  · subst a
    rw [mul_inv_cancel, smul_smul, ← Units.val_mul]
    congr 2
    simp [antipodeScalar, mul_comm]
  · exact smul_zero _

/-- The coevaluation element β = ∑_a ω(a,a⁻¹,a)p_a. -/
def coevaluationElement : D :=
  (projections h n).diagonal (fun a => (ω a a⁻¹ a : kˣ).val)

/-- β acts on an arrow from the right by its source-flux eigenvalue. -/
theorem basis_mul_coevaluation (a x : G) :
    E (a,x) * coevaluationElement h n =
      (ω (rightConjugation x a) (rightConjugation x a)⁻¹ (rightConjugation x a) : kˣ).val • E (a,x) :=
  (projections h n).mul_diagonal _ (rightConjugation x a) _ (basis_mul_projection h n a x)

end CatLib.TwistedDouble
