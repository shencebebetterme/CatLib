/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Ribbon elements of a quasitriangular Hopf algebra: equivalent forms of the definition, the
balancing element, factorizability.
-/
public import CatLib.HopfAlgebra.QuantumTrace
public import CatLib.HopfAlgebra.Ribbon
public import CatLib.HopfAlgebra.Contraction
public import CatLib.HopfAlgebra.Drinfeld

@[expose] public section
/-! # Ribbon elements, the balancing element and factorizability -/

open TensorProduct HopfAlgebra

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### Generalities -/

/-- The inverse of a central unit is central. -/
theorem ringInverse_central {v : A} (hv : IsUnit v) (hc : ∀ x : A, v * x = x * v) (x : A) :
    Ring.inverse v * x = x * Ring.inverse v := by
  calc Ring.inverse v * x = Ring.inverse v * x * (v * Ring.inverse v) := by
        rw [Ring.mul_inverse_cancel v hv, mul_one]
    _ = Ring.inverse v * (v * x) * Ring.inverse v := by rw [hc x]; simp only [mul_assoc]
    _ = x * Ring.inverse v := by rw [← mul_assoc, Ring.inverse_mul_cancel v hv, one_mul]

/-- The antipode maps units to units. -/
theorem isUnit_antipode {x : A} (hx : IsUnit x) : IsUnit (antipode k x) := by
  obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.mp hx
  refine isUnit_iff_exists.mpr ⟨antipode k y, ?_, ?_⟩
  · rw [← antipode_mul_antidistrib, hyx, antipode_one]
  · rw [← antipode_mul_antidistrib, hxy, antipode_one]

/-- The antipode commutes with the inverse of a unit. -/
theorem antipode_ringInverse {x : A} (hx : IsUnit x) :
    antipode k (Ring.inverse x) = Ring.inverse (antipode k x) := by
  have h1 : antipode k (Ring.inverse x) * antipode k x = 1 := by
    rw [← antipode_mul_antidistrib, Ring.mul_inverse_cancel x hx, antipode_one]
  calc antipode k (Ring.inverse x)
      = antipode k (Ring.inverse x) * (antipode k x * Ring.inverse (antipode k x)) := by
        rw [Ring.mul_inverse_cancel _ (isUnit_antipode hx), mul_one]
    _ = Ring.inverse (antipode k x) := by rw [← mul_assoc, h1, one_mul]

/-- The flip of `A ⊗ A` exchanges `ε ⊗ id` and `id ⊗ ε`. -/
theorem counitLeft_comm (X : A ⊗[k] A) :
    counitLeft k A (TensorProduct.comm k A A X) = counitRight k A X := by
  induction X using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### Redundancies among the axioms of a ribbon element -/

/-- If `Δ(v) R₂₁ R = v ⊗ v` for an invertible `v` and a universal R-matrix `R`, then
`ε(v) = 1`. -/
theorem IsUniversalRMatrix.counit_eq_one_of_comul_mul {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) :
    Coalgebra.counit (R := k) v = 1 := by
  have h := congrArg (counitLeft k A) hΔ
  rw [map_mul, map_mul, counitLeft_comul, counitLeft_comm, hR.counitRight_eq_one,
    hR.counitLeft_eq_one, mul_one, mul_one, counitLeft_tmul] at h
  have h1 : (1 : A) = Coalgebra.counit (R := k) v • (1 : A) := by
    calc (1 : A) = v * Ring.inverse v := (Ring.mul_inverse_cancel v hv).symm
      _ = (Coalgebra.counit (R := k) v • v) * Ring.inverse v := by rw [← h]
      _ = Coalgebra.counit (R := k) v • (1 : A) := by
        rw [smul_mul_assoc, Ring.mul_inverse_cancel v hv]
  have h2 := congrArg (Coalgebra.counit (R := k)) h1
  rw [map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one] at h2
  exact h2.symm

/-- For a universal R-matrix `R` with Drinfeld element `u` and an invertible `v` with
`Δ(v) R₂₁ R = v ⊗ v`, the element `u v⁻¹` is group-like. -/
theorem IsUniversalRMatrix.isGroupLikeElem_balancingElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) :
    IsGroupLikeElem k (balancingElement k R v) := by
  have h1 : v * Ring.inverse v = 1 := Ring.mul_inverse_cancel v hv
  have h2 : Ring.inverse v * v = 1 := Ring.inverse_mul_cancel v hv
  have hε : Coalgebra.counit (R := k) (Ring.inverse v) = 1 := by
    have := congrArg (Coalgebra.counit (R := k)) h1
    rwa [Bialgebra.counit_mul, hR.counit_eq_one_of_comul_mul hv hΔ, one_mul,
      Bialgebra.counit_one] at this
  have hQ : TensorProduct.comm k A A R * R =
      Coalgebra.comul (R := k) (Ring.inverse v) * (v ⊗ₜ[k] v) := by
    rw [← hΔ, ← mul_assoc, ← Bialgebra.comul_mul, h2, Bialgebra.comul_one, one_mul]
  refine ⟨by rw [balancingElement, Bialgebra.counit_mul, hR.counit_drinfeldElement, hε,
    one_mul], ?_⟩
  have h3 : Coalgebra.comul (R := k) (balancingElement k R v) * (v ⊗ₜ[k] v) =
      drinfeldElement k R ⊗ₜ[k] drinfeldElement k R := by
    rw [balancingElement, Bialgebra.comul_mul, mul_assoc, ← hQ, hR.comul_drinfeldElement_mul]
  have h4 := congrArg (· * (Ring.inverse v ⊗ₜ[k] Ring.inverse v)) h3
  simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, h1] at h4
  rw [← Algebra.TensorProduct.one_def, mul_one] at h4
  exact h4

/-- For a universal R-matrix `R` with Drinfeld element `u` and a central invertible `v` with
`Δ(v) R₂₁ R = v ⊗ v`, conjugation by `g = u v⁻¹` is the square of the antipode. -/
theorem IsUniversalRMatrix.isPivotalElem_balancingElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v) (hc : ∀ x : A, v * x = x * v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) :
    IsPivotalElem k (balancingElement k R v) := by
  have hg := hR.isGroupLikeElem_balancingElement hv hΔ
  refine ⟨hg, fun x => ?_⟩
  have h5 : antipode k (antipode k x) * balancingElement k R v = balancingElement k R v * x := by
    rw [balancingElement, ← mul_assoc, hR.antipode_antipode_mul_drinfeldElement, mul_assoc,
      mul_assoc, ringInverse_central hv hc x]
  calc antipode k (antipode k x)
      = antipode k (antipode k x) * (balancingElement k R v *
          antipode k (balancingElement k R v)) := by rw [hg.mul_antipode_cancel, mul_one]
    _ = balancingElement k R v * x * antipode k (balancingElement k R v) := by
        rw [← mul_assoc, h5]

/-- The antipode of a central element is central, when the antipode is surjective. -/
theorem antipode_central (hS : Function.Surjective (antipode k (A := A))) {v : A}
    (hc : ∀ x : A, v * x = x * v) (x : A) : antipode k v * x = x * antipode k v := by
  obtain ⟨y, rfl⟩ := hS x
  rw [← antipode_mul_antidistrib, ← antipode_mul_antidistrib, hc]

/-- Moving two central elements `p`, `q` inside a product. -/
theorem mul_mul_mul_of_central {p q : A} (hp : ∀ x : A, p * x = x * p)
    (hq : ∀ x : A, q * x = x * q) (v w a b : A) :
    (v * p) * (w * q) * (a * b) = v * w * (a * p * (q * b)) := by
  calc (v * p) * (w * q) * (a * b) = v * (p * w) * (q * a) * b := by simp only [mul_assoc]
    _ = v * (w * p) * (a * q) * b := by rw [hp w, hq a]
    _ = v * w * (p * a) * (q * b) := by simp only [mul_assoc]
    _ = v * w * (a * p) * (q * b) := by rw [hp a]
    _ = v * w * (a * p * (q * b)) := by simp only [mul_assoc]

/-- For a universal R-matrix `R` with Drinfeld element `u` and a central invertible `v` with
`Δ(v) R₂₁ R = v ⊗ v`, one has `u S(u) = v S(v)`. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_antipode {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v) (hc : ∀ x : A, v * x = x * v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) :
    drinfeldElement k R * antipode k (drinfeldElement k R) = v * antipode k v := by
  have hSv := isUnit_antipode (k := k) hv
  have h1 : v * Ring.inverse v = 1 := Ring.mul_inverse_cancel v hv
  have h2 : antipode k v * Ring.inverse (antipode k v) = 1 := Ring.mul_inverse_cancel _ hSv
  have hp := ringInverse_central hv hc
  have hq := ringInverse_central hSv (antipode_central hR.antipode_bijective.2 hc)
  have hg := (hR.isGroupLikeElem_balancingElement hv hΔ).mul_antipode_cancel
  rw [balancingElement, antipode_mul_antidistrib, antipode_ringInverse hv] at hg
  calc drinfeldElement k R * antipode k (drinfeldElement k R)
      = (v * Ring.inverse v) * (antipode k v * Ring.inverse (antipode k v)) *
          (drinfeldElement k R * antipode k (drinfeldElement k R)) := by
        rw [h1, h2, one_mul, one_mul]
    _ = v * antipode k v * (drinfeldElement k R * Ring.inverse v *
          (Ring.inverse (antipode k v) * antipode k (drinfeldElement k R))) :=
        mul_mul_mul_of_central hp hq _ _ _ _
    _ = v * antipode k v := by rw [hg, mul_one]

/-- For a universal R-matrix `R` with Drinfeld element `u` and a central invertible `v` with
`Δ(v) R₂₁ R = v ⊗ v`: `v² = u S(u)` if and only if `S(v) = v`. -/
theorem IsUniversalRMatrix.sq_iff_antipode_eq {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v) (hc : ∀ x : A, v * x = x * v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) :
    v * v = drinfeldElement k R * antipode k (drinfeldElement k R) ↔ antipode k v = v := by
  rw [hR.drinfeldElement_mul_antipode hv hc hΔ]
  constructor
  · intro h
    exact (hv.mul_left_cancel h).symm
  · intro h
    rw [h]

/-! ### Equivalent forms of the definition -/

/-- The form of the definition with only the coproduct and antipode conditions: an
invertible central `v` with `Δ(v) R₂₁ R = v ⊗ v` and `S(v) = v` is a ribbon element. -/
theorem IsUniversalRMatrix.isRibbonElement_of_antipode_eq {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v) (hc : ∀ x : A, v * x = x * v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v)
    (hS : antipode k v = v) : IsRibbonElement k R v :=
  { hR with
    isUnit_ribbon := hv
    central := hc
    sq := (hR.sq_iff_antipode_eq hv hc hΔ).mpr hS
    antipode_eq := hS
    counit_eq := hR.counit_eq_one_of_comul_mul hv hΔ
    comul_mul := hΔ }

/-! ### Examples of ribbon elements -/

/-! ### The balancing element -/

/-- **The balancing element is pivotal**: for a ribbon element `v` of a universal R-matrix `R`
with Drinfeld element `u`, the element `g = u v⁻¹` is group-like and `S²(x) = g x g⁻¹`. -/
theorem IsRibbonElement.isPivotalElem_balancingElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) : IsPivotalElem k (balancingElement k R v) :=
  hv.toIsUniversalRMatrix.isPivotalElem_balancingElement hv.isUnit_ribbon hv.central hv.comul_mul

/-! ### Factorizability -/

/-- Factorizability in terms of the contraction map: a universal R-matrix `R` is factorizable
exactly when `f ↦ (id ⊗ f)(R₂₁ R)` is bijective. -/
theorem isFactorizable_iff_bijective_contractSnd {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsFactorizable k R ↔ Function.Bijective (contractSnd k (TensorProduct.comm k A A R * R)) :=
  ⟨fun h => h.bijective, fun h => ⟨hR, h⟩⟩

/-- When `A` has a finite basis, a universal R-matrix `R` is factorizable exactly when
`R₂₁ R = ∑ bᵢ ⊗ b'ᵢ` for two bases `b`, `b'` of `A`. -/
theorem isFactorizable_iff_exists_basis {ι : Type*} [Fintype ι] (b₀ : Module.Basis ι k A)
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsFactorizable k R ↔ ∃ b b' : Module.Basis ι k A,
      TensorProduct.comm k A A R * R = ∑ i, b i ⊗ₜ[k] b' i := by
  classical
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_basis_of_bijective_contractSnd b₀ h.bijective
    exact ⟨b, b₀, hb⟩
  · rintro ⟨b, b', h⟩
    rw [isFactorizable_iff_bijective_contractSnd hR, h]
    exact bijective_contractSnd_sum_basis b b'

/-! ### A ribbon Hopf algebra is spherical -/

variable (k) in
/-- The linear map `α ⊗ β ↦ α S(β)`. -/
noncomputable def mulAntipode : A ⊗[k] A →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ (antipode k).lTensor A

/-- `mulAntipode` on pure tensors. -/
@[simp]
theorem mulAntipode_tmul (a b : A) : mulAntipode k (a ⊗ₜ[k] b) = a * antipode k b := by
  simp [mulAntipode]

/-- `S(∑ S(β) α) = ∑ S(α) S²(β)`: the antipode of the Drinfeld map. -/
theorem antipode_drinfeldMap (X : A ⊗[k] A) :
    antipode k (drinfeldMap k X) =
      mulAntipode k (TensorProduct.map (antipode k) (antipode k) X) := by
  induction X using TensorProduct.inductionOn with
  | tmul a b => simp [antipode_mul_antidistrib]
  | add x y hx hy => simp [hx, hy]

/-- The antipode of the Drinfeld element `u = ∑ S(β) α` of a universal R-matrix `R = ∑ α ⊗ β`
is `∑ α S(β)`. -/
theorem IsUniversalRMatrix.antipode_drinfeldElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) : antipode k (drinfeldElement k R) = mulAntipode k R := by
  rw [drinfeldElement_eq, antipode_drinfeldMap, hR.map_antipode]

end Hopf
