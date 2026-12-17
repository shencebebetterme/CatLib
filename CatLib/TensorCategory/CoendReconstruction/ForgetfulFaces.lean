/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:24:51 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.ForgetfulHochschild
public import CatLib.CategoryTheory.Homological.AugmentedHochschildFaces

/-! # The Davydov–Yetter faces of the forgetful functor

A matrix entry of an outside identity is the covector applied to the
vector. An inside face evaluates the original cochain on the tensor
product of the adjacent objects, using the tensorator on vectors and
its dual on covectors. The resulting alternating sum is (7.78);
these entries determine every natural endomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule.Hochschild
open CategoryTheory Limits MonoidalCategory MatrixCoefficient Module
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H]

local notation "U" => forget k H
local notation "V" => ModuleCat.of k H
local notation "A" => AugmentedHochschild.algebraObject k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "M" => AugmentedHochschild.trivialBimodule k H (ε)
local notation "Ent" => Entry (forget k H)

/-- Evaluate an endomorphism of a tuple on a pure vector and covector. -/
abbrev matrixValue (n : ℕ) (t : term k H n) (w : Fin n → Ent) : k :=
  entryCovector (U) n w ((t.asHom.app (entryTuple (U) n w)).hom (entryVector (U) n w))

/-- Equation (7.78) in matrix entries of the original tensor fibers. -/
def faces (n : ℕ) (t : term k H n) (w : Fin (n+1) → Ent) : k :=
  (w 0).covector (w 0).vector * matrixValue k H n t (w ∘ Fin.succ) -
    AugmentedHochschild.internalFaces (tensorEntry k H) n (matrixValue k H n t) w -
      ((-1 : ℤ)^n) • ((w (Fin.last n)).covector (w (Fin.last n)).vector *
        matrixValue k H n t (w ∘ Fin.castSucc))

/-- Transport of the bar differential gives the actual natural-cochain
differential. Every internal face tensors a pair of adjacent comodules. -/
theorem d_matrix (n : ℕ) (t : term k H n) (w : Fin (n+1) → Ent) :
    matrixValue k H (n+1) ((d k H n).hom t) w = faces k H n t w := by
  let f : InternalHochschild.power (C := ModuleCat k) (A) n ⟶ ModuleCat.of k k :=
    (comparison k H n).symm t
  have e : f.hom = cochainsEquiv k H n t := rfl
  have eval (v : Fin n → Ent) : f.hom (purePower (V) n (coefficientOfEntry k H ∘ v)) =
      matrixValue k H n t v := by rw [e]; exact cochainsEquiv_matrix k H n t v
  have hd : cochainsEquiv k H (n+1) ((d k H n).hom t) =
      (InternalHochschild.differential (A) k (M) n f).hom := by
    change cochainsEquiv k H (n+1) ((cochainsEquiv k H (n+1)).symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  let c := coefficientOfEntry k H
  have mid := AugmentedHochschild.internalFaces_map c (tensorEntry k H) (· * ·)
    (coefficientOfEntry_tensor k H) n (fun v => f.hom (purePower (V) n v)) w
  unfold matrixValue
  rw [← cochainsEquiv_matrix, hd]
  refine (AugmentedHochschild.differential_pure (ε) n f (c ∘ w)).trans ?_
  change (ε) (c (w 0)) * f.hom (purePower (V) n (c ∘ (w ∘ Fin.succ))) -
    AugmentedHochschild.internalFaces (· * ·) n (fun v => f.hom (purePower (V) n v)) (c ∘ w) -
    ((-1 : ℤ)^n) • ((ε) (c (w (Fin.last n))) * f.hom (purePower (V) n (c ∘ (w ∘ Fin.castSucc)))) = _
  rw [← mid]
  change _ - AugmentedHochschild.internalFaces (tensorEntry k H) n
    (fun v => f.hom (purePower (V) n (coefficientOfEntry k H ∘ v))) w - _ = _
  rw [funext eval, eval, eval]
  simp only [c, counit_coefficientOfEntry]
  rfl

/-- The face equation uniquely characterizes the differential even when H
is infinite-dimensional and no semisimplicity is available. -/
theorem eq_d_iff (n : ℕ) (t : term k H n) (s : term k H (n+1)) :
    s = (d k H n).hom t ↔ ∀ w, matrixValue k H (n+1) s w = faces k H n t w := by
  refine ⟨fun h w => h ▸ d_matrix k H n t w, fun h => ?_⟩
  apply cochain_ext k H
  intro w
  exact (h w).trans (d_matrix k H n t w).symm

end CatLib.FiniteRightComodule.Hochschild
