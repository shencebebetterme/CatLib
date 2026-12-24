/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:59:33 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Coaction
public import CatLib.HopfAlgebra.Radford.BraidedHopf

/-! # The square of the braided antipode in an involutive bosonization -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent.Coaction
open IntegralPairing WithConv Module Coalgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V]
    (d : LeftCoaction k H V) (ρ : H →ₐ[k] End k V)
local notation "F" => WithConv (End k H)

variable {A : Type*} [Ring A] [HopfAlgebra k A] (s : End k V)

def contract (i : H →ₐc[k] A) (j : V →ₗ[k] A) : H ⊗[k] V →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ TensorProduct.map i.toLinearMap (HopfAlgebra.antipode k ∘ₗ j)

/-- Coordinates in the ordinary Hopf algebra. For the biproduct V # H
the two maps used below are j(x) = x # 1 and p(x # h) = ε(h)x. -/
structure Coordinates (i : H →ₐc[k] A) (j : V →ₗ[k] A) (p : A →ₗ[k] V) : Prop where
  section_eq : ∀ x, p (j x) = x
  left : ∀ h a, p (i h * a) = ρ h (p a)
  right : ∀ a h, p (a * i h) = counit (R := k) h • p a
  antipode : ∀ x, j (s x) = contract i j (d.coact x)

variable {d ρ s} {i : H →ₐc[k] A} {j : V →ₗ[k] A} {p : A →ₗ[k] V}
    (P : Coordinates d ρ s i j p) (inv : HopfAlgebra.antipode k (A := A) ^ 2 = 1)
include P inv

theorem project_antipode (x : V) : p (HopfAlgebra.antipode k (j (s x))) = x := by
  have e (t : H ⊗[k] V) :
      p (HopfAlgebra.antipode k (contract i j t)) =
        TensorProduct.lid k V ((counit (R := k)).rTensor V t) := by
    induction t with
    | tmul h y =>
      change p (HopfAlgebra.antipode k (i h * HopfAlgebra.antipode k (j y))) =
        counit (R := k) h • y
      rw [HopfAlgebra.antipode_mul_antidistrib,
        show HopfAlgebra.antipode k (HopfAlgebra.antipode k (j y)) = j y from
          DFunLike.congr_fun inv (j y),antipode_bialgHom,P.right,
          HopfAlgebra.counit_antipode,P.section_eq]
    | add a b ha hb => simp only [map_add,ha,hb]
  rw [P.antipode,e]
  have h : (counit (R := k)).rTensor V (d.coact x) = 1 ⊗ₜ[k] x := LinearMap.congr_fun d.counit x
  rw [h,TensorProduct.lid_tmul,one_smul]

theorem square (hs : ∀ x, d.coact (s x) = s.lTensor H (d.coact x)) :
    s^2 = evaluate d ρ (toConv LinearMap.id) := by
  have e (t : H ⊗[k] V) :
      p (contract i j (s.lTensor H t)) = TensorProduct.lift ρ.toLinearMap t := by
    induction t with
    | tmul h y =>
      change p (i h * HopfAlgebra.antipode k (j (s y))) = ρ h y
      rw [P.left,project_antipode P inv]
    | add a b ha hb => simp only [map_add,ha,hb]
  apply LinearMap.ext
  intro x
  change s (s x) = _
  rw [← P.section_eq (s (s x)),P.antipode,hs,e]
  rfl

variable [FiniteDimensional k H] [IsSemisimpleRing H]
    (hs : ∀ x, d.coact (s x) = s.lTensor H (d.coact x))
include hs

theorem cubic_bound (co : IsCosemisimpleCoalgebra k H) :
    orderOf s ∣ 2 * finrank k H ^ 3 :=
  (order d ρ s hs (square P inv hs) (antipode_sq_and_finrank co).1).trans
    (Nat.mul_dvd_mul_left _ (cubic k H co))

theorem triangular_bound [CharZero k] (q : QuasitriangularStructure k H) (tri : q.IsTriangular) :
    orderOf s ∣ 2 * finrank k H :=
  (order d ρ s hs (square P inv hs) (IntegralPairing.antipode_sq_eq_one k H)).trans
    (Nat.mul_dvd_mul_left _ (triangular q tri))

omit P inv hs
open RadfordBiproduct

section
variable (i : H →ₐc[k] A) (π : A →ₐc[k] H) (split : ∀ h : H, π (i h) = h)
local notation "B" => rangeAlgebra i π split
local notation "S" => coinvariantAntipode i π split
local notation "j₀" => AlgHom.toLinearMap (Subalgebra.val (rangeAlgebra i π split))

omit [FiniteDimensional k H] [IsSemisimpleRing H] in
theorem coinvariant_coordinates :
    Coordinates (leftCoaction i π split) (moduleAction i π split) (S) i (j₀)
      (project i π split) where
  section_eq := project_coinvariant i π split
  left h a := Subtype.ext (projection_mul_projection i π split (i h) a).symm
  right a h := Subtype.ext (projection_mul_inclusion i π split a h)
  antipode x := by
    let M := LinearMap.mul' k A ∘ₗ TensorProduct.map i.toLinearMap (HopfAlgebra.antipode k)
    have e (t : H ⊗[k] B) :
        contract i (j₀) t = M (Algebra.TensorProduct.map (AlgHom.id k H)
          (rangeAlgebra i π split).val t) := by
      induction t with
      | tmul h b => rfl
      | add a b ha hb => simp only [map_add,ha,hb]
    change antipodeLift i π x.val = contract i (j₀) (algebraCoaction i π split x)
    rw [e,include_projectedCoaction]
    let r := ℛ k x.val
    rw [antipodeLift_apply i π r]
    change _ = M (TensorProduct.map π.toLinearMap LinearMap.id (comul x.val))
    rw [← r.eq,map_sum,map_sum]
    rfl

theorem coinvariant_cubic [FiniteDimensional k A] [IsSemisimpleRing A]
    (ca : IsCosemisimpleCoalgebra k A) (ch : IsCosemisimpleCoalgebra k H) :
    orderOf (S) ∣ 2 * finrank k H ^ 3 :=
  cubic_bound (coinvariant_coordinates i π split) (antipode_sq_and_finrank ca).1
    (coinvariantAntipode_colinear i π split) ch

theorem coinvariant_triangular [CharZero k] [FiniteDimensional k A] [IsSemisimpleRing A]
    (q : QuasitriangularStructure k H) (tri : q.IsTriangular) :
    orderOf (S) ∣ 2 * finrank k H :=
  triangular_bound (coinvariant_coordinates i π split) (IntegralPairing.antipode_sq_eq_one k A)
    (coinvariantAntipode_colinear i π split) q tri

end

end CatLib.HopfExponent.Coaction
