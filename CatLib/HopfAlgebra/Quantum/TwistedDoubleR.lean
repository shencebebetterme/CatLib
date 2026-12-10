module

public import CatLib.HopfAlgebra.Quantum.TwistedDoubleQuasiHopf
public import CatLib.GroupTheory.TwistedActionAlgebraUnits

/-! # The DPR R-element and opposite coproduct

The invertible two-tensor R = ∑_a p_a ⊗ U_a uses the translation
U_a = ∑_g E(g,a). It intertwines the coproduct with its flip.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open TensorProduct
open scoped BigOperators Classical
variable {G k : Type*} [Group G] [Fintype G] [Field k] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "D" => Algebra h n
local notation "E" => basis h n
local notation "P" => (fun g : G => E (g,1))
local notation "θ" => doubleTheta ω
local notation "γ" => conjugationCochain ω

/-- The unit U_x is the sum of E(s,x) over all target fluxes s. -/
abbrev translation (x : G) : Dˣ := TwistedActionAlgebra.translation (thetaCocycle h n) x

theorem translation_val (x : G) : (translation h n x).val = ∑ s : G, E (s,x) := by
  simp [translation,TwistedActionAlgebra.translation,TwistedActionAlgebra.weighted,basis]

/-- Right multiplication by U_y appends y with weight θ_g(x,y). -/
theorem basis_mul_translation (g x y : G) : E (g,x) * (translation h n y).val =
    ((θ g x y : kˣ) : k) • E (g,x*y) := by
  rw [translation_val,Finset.mul_sum]
  simp only [basis_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- Left multiplication by U_x moves a target flux t to xtx⁻¹. -/
theorem translation_mul_basis (x t y : G) : (translation h n x).val * E (t,y) =
    ((θ (MulAut.conj x t) x y : kˣ) : k) • E (MulAut.conj x t,x*y) := by
  rw [translation_val,Finset.sum_mul,Finset.sum_eq_single (MulAut.conj x t)]
  · simp [basis_mul,rightConjugation,mul_assoc]
  · intro s _ ne
    have e : rightConjugation x s ≠ t := by
      intro eq
      exact ne (by simpa [rightConjugation,mul_assoc] using congrArg (MulAut.conj x) eq)
    simp only [basis_mul,e,ite_false]
  · simp

/-- The DPR R-matrix as an explicit unit R = ∑_a E(a,1) ⊗ U_a in the tensor square. -/
def rMatrix : (D ⊗[k] D)ˣ := (projections h n).tensorDiagonalUnit (translation h n)

/-- The expansion of R is indexed by two independent fluxes of G. -/
theorem rMatrix_val : (rMatrix h n).val = ∑ a : G, P a ⊗ₜ[k] (translation h n a).val := rfl

private theorem r_left (a b x : G) : (rMatrix h n).val * (E (a,x) ⊗ₜ[k] E (b,x)) =
    ((θ (MulAut.conj a b) a x : kˣ) : k) •
      (E (a,x) ⊗ₜ[k] E (MulAut.conj a b,a*x)) := by
  rw [rMatrix_val,Finset.sum_mul,Finset.sum_eq_single a]
  · simp [Algebra.TensorProduct.tmul_mul_tmul, projection_mul_basis, translation_mul_basis]
  · intro t _ ne
    simp [Algebra.TensorProduct.tmul_mul_tmul,projection_mul_basis,ne]
  · simp

private theorem r_right (a b x : G) : (E (a,x) ⊗ₜ[k] E (b,x)) * (rMatrix h n).val =
    ((θ b x (rightConjugation x a) : kˣ) : k) •
      (E (a,x) ⊗ₜ[k] E (b,x*rightConjugation x a)) := by
  rw [rMatrix_val,Finset.mul_sum,Finset.sum_eq_single (rightConjugation x a)]
  · simp [Algebra.TensorProduct.tmul_mul_tmul, basis_mul_projection, basis_mul_translation]
  · intro t _ ne
    simp only [Algebra.TensorProduct.tmul_mul_tmul,basis_mul_projection,ne,ite_false,TensorProduct.zero_tmul]
  · simp

-- The mixed coefficient for the braiding uses only cancellation of the common ω factors.
omit [Fintype G] in
private theorem crossing_scalar (a b x : G) :
    γ x a b * θ (MulAut.conj a b) a x = γ x (MulAut.conj a b) a * θ (MulAut.conj a b) x (rightConjugation x a) := by
  have r : x * rightConjugation x a = a*x := by simp [rightConjugation,← mul_assoc]
  have l : rightConjugation a (MulAut.conj a b) = b := by simp [rightConjugation,mul_assoc]
  have t : rightConjugation (a*x) (MulAut.conj a b) = rightConjugation x b := by
    simp [rightConjugation,mul_assoc]
  apply Additive.ofMul.injective
  simp only [doubleTheta,conjugationCochain,r,l,t,ofMul_mul,ofMul_div]
  abel

private theorem r_basis (g x : G) : (rMatrix h n).val * coproduct h n (E (g,x)) =
    (Algebra.TensorProduct.comm k D D (coproduct h n (E (g,x)))) * (rMatrix h n).val := by
  rw [coproduct_basis]
  simp only [Finset.mul_sum, mul_smul_comm,r_left, map_sum,map_smul,Algebra.TensorProduct.comm_tmul,
    Finset.sum_mul,smul_mul_assoc,r_right,smul_smul]
  -- If the flipped term is labeled (d,d⁻¹g), put d = ga⁻¹, so d⁻¹g = a.
  let e := (Equiv.inv G).trans (Equiv.mulLeft g)
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro a _
  have dst : MulAut.conj a (a⁻¹*g) = g*a⁻¹ := by simp
  have src : x*rightConjugation x a = a*x := by simp [rightConjugation,← mul_assoc]
  have sc := congrArg Units.val (crossing_scalar (ω := ω) a (a⁻¹*g) x)
  simp only [Units.val_mul,dst] at sc
  simpa only [e,Equiv.trans_apply,Equiv.inv_apply,Equiv.coe_mulLeft,mul_inv_rev,inv_inv,
    mul_assoc,inv_mul_cancel,mul_one,dst,src] using
    congrArg (fun c : k => c • (E (a,x) ⊗ₜ[k] E (g*a⁻¹,a*x))) sc

/-- The R-element intertwines the actual algebra maps R Δ(z) = Δᵒᵖ(z) R. -/
theorem rMatrix_intertwines (z : D) : (rMatrix h n).val * coproduct h n z =
    (Algebra.TensorProduct.comm k D D (coproduct h n z)) * (rMatrix h n).val := by
  rw [← (basis h n).sum_repr z]
  simp only [map_sum,map_smul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  apply Finset.sum_congr rfl
  rintro ⟨g,x⟩ _
  exact congrArg (_ • ·) (r_basis h n g x)

end CatLib.TwistedDouble
