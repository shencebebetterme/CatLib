/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:38:02 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.CharacterFaces

/-! # Reading and constructing associators in Fourier coordinates

For a split commutative Hopf algebra the character evaluations determine
the tensor. In particular, the scalar cocycle describes the full associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra.Character
open TensorProduct FiniteFunctions
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

local notation "D" => WithConv (H →ₐ[k] k)
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "T₄" => H ⊗[k] (H ⊗[k] (H ⊗[k] H))
local notation "Δ" => Coalgebra.comul (R := k) (A := H)
local notation "ε" => Coalgebra.counit (R := k) (A := H)

section
variable {R : Type*} [CommRing R] [Algebra k R]
local notation "Points" => WithConv (H →ₐ[k] R)

/-- Values of the associator on triples of points over a commutative k-algebra. -/
def pointValues (φ : (T₃)ˣ) (a b c : Points) : Rˣ :=
  Units.map (eval₃ a b c).toMonoidHom φ

@[simp] theorem pointValues_val (φ : (T₃)ˣ) (a b c : Points) :
    (pointValues φ a b c).val = eval₃ a b c φ.val := rfl

end

theorem point_pentagon (R : Type*) [CommRing R] [Bialgebra k R]
    (Q : QuasiBialgebra k H) (hΔ : Q.delta = Bialgebra.comulAlgHom k H) :
    IsAssociatorCocycle (pointValues (R:=R) Q.associator) := by
  intro a b c d
  apply Units.ext
  have e := congrArg (eval₄ a b c d) Q.pentagon
  rw [hΔ] at e
  change eval₄ a b c d (((Δ).lTensor H |>.lTensor H) Q.associator.val *
    deltaFirst (Δ) Q.associator.val) = eval₄ a b c d
    ((1 : H) ⊗ₜ[k] Q.associator.val * deltaMiddle (Δ) Q.associator.val *
      appendOne Q.associator.val) at e
  simp only [map_mul, first, middle, last, append, four, map_one, one_mul] at e
  simp only [Units.val_mul, pointValues_val]
  exact (mul_comm _ _).trans (e.trans (by ac_rfl))

theorem point_unit {R : Type*} [CommRing R] [Algebra k R] (Q : QuasiBialgebra k H) (hε : Q.counit = Bialgebra.counitAlgHom k H)
    (a b : WithConv (H →ₐ[k] R)) : pointValues Q.associator a 1 b = 1 := by
  apply Units.ext
  rw [pointValues_val, ← counit]
  have e := Q.normalized
  rw [hε] at e
  exact (congrArg (eval₂ a b) e).trans (map_one _)

/-- Values on triples of one-dimensional representations. -/
abbrev coefficients (φ : (T₃)ˣ) (a b c : D) : kˣ := pointValues φ a b c

@[simp] theorem coeff_val (φ : (T₃)ˣ) (a b c : D) :
    (coefficients φ a b c).val = eval₃ a b c φ.val := rfl

theorem scalar_pentagon (Q : QuasiBialgebra k H) (hΔ : Q.delta = Bialgebra.comulAlgHom k H) :
    IsAssociatorCocycle (coefficients Q.associator) :=
  point_pentagon k Q hΔ

theorem scalar_unit (Q : QuasiBialgebra k H) (hε : Q.counit = Bialgebra.counitAlgHom k H)
    (a b : D) : coefficients Q.associator a 1 b = 1 :=
  point_unit Q hε a b

variable [FiniteDimensional k H] [CharZero k] [IsAlgClosed k]

private theorem ext₁ (x y : H) (h : ∀ a : D, a x = a y) : x = y :=
  (FiniteFunctions.classification k H).injective (funext h)

private theorem ext₂ (x y : T₂) (h : ∀ a b : D, eval₂ a b x = eval₂ a b y) : x = y := by
  apply FiniteDual.tensor_ext (fun a : D => a.ofConv.toLinearMap)
    (fun a : D => a.ofConv.toLinearMap) ext₁ ext₁
  intro a b
  have ev (t : T₂) :
      FiniteDual.pair a.ofConv.toLinearMap b.ofConv.toLinearMap t = eval₂ a b t := by
    induction t with
    | tmul _ _ => rfl
    | add _ _ h j => simp only [map_add, h, j]
  rw [ev, ev, h]

theorem ext₃ (x y : T₃) (h : ∀ a b c : D, eval₃ a b c x = eval₃ a b c y) : x = y := by
  apply FiniteDual.tensor_ext (fun a : D => a.ofConv.toLinearMap)
    (fun bc : (D) × (D) => (eval₂ bc.1 bc.2).toLinearMap) ext₁
    (fun x y e => ext₂ x y fun b c => e (b,c))
  rintro a ⟨b,c⟩
  have ev (t : T₃) :
      FiniteDual.pair a.ofConv.toLinearMap (eval₂ b c).toLinearMap t = eval₃ a b c t := by
    induction t with
    | tmul _ _ => rfl
    | add _ _ h j => simp only [map_add, h, j]
  exact (ev x).trans ((h a b c).trans (ev y).symm)

private theorem ext₄ (x y : T₄)
    (h : ∀ a b c d : D, eval₄ a b c d x = eval₄ a b c d y) : x = y := by
  apply FiniteDual.tensor_ext (fun a : D => a.ofConv.toLinearMap)
    (fun t : (D) × (D) × (D) => (eval₃ t.1 t.2.1 t.2.2).toLinearMap) ext₁
    (fun x y e => ext₃ x y fun b c d => e (b,c,d))
  rintro a ⟨b,c,d⟩
  have ev (t : T₄) :
      FiniteDual.pair a.ofConv.toLinearMap (eval₃ b c d).toLinearMap t = eval₄ a b c d t := by
    induction t with
    | tmul _ _ => rfl
    | add _ _ h j => simp only [map_add, h, j]
  exact (ev x).trans ((h a b c d).trans (ev y).symm)

/-- A tensor with normalized 3-cocycle values on the character group
defines a quasi-bialgebra with the original coproduct and counit. -/
def withAssociator (φ : (T₃)ˣ) (pent : IsAssociatorCocycle (coefficients φ))
    (unit : ∀ a b, coefficients φ a 1 b = 1) : QuasiBialgebra k H where
  delta := Bialgebra.comulAlgHom k H
  counit := Bialgebra.counitAlgHom k H
  associator := φ
  quasi_coassoc x := by
    change (Δ).lTensor H ((Δ) x) = φ.val *
      TensorProduct.assoc k H H H ((Δ).rTensor H ((Δ) x)) * (φ⁻¹).val
    rw [mul_comm φ.val, mul_assoc, Units.mul_inv, mul_one, Coalgebra.coassoc_apply]
  pentagon := by
    apply ext₄
    intro a b c d
    have e := congrArg Units.val (pent a b c d)
    simp only [Units.val_mul, coeff_val] at e
    change eval₄ a b c d (((Δ).lTensor H |>.lTensor H) φ.val *
      deltaFirst (Δ) φ.val) = eval₄ a b c d
      ((1 : H) ⊗ₜ[k] φ.val * deltaMiddle (Δ) φ.val * appendOne φ.val)
    simp only [map_mul, first, middle, last, append, four, map_one, one_mul]
    exact (mul_comm _ _).trans (e.trans (by ac_rfl))
  counit_left x := by simp [Bialgebra.counitAlgHom, Bialgebra.comulAlgHom]
  counit_right x := by simp [Bialgebra.counitAlgHom, Bialgebra.comulAlgHom]
  normalized := by
    apply ext₂
    intro a b
    exact (counit a b φ.val).trans ((congrArg Units.val (unit a b)).trans (map_one _).symm)

end CatLib.QuasiBialgebra.Character
