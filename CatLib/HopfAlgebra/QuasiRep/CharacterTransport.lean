/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:39:12 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.CharacterAssociator
public import CatLib.HopfAlgebra.QuasiRep.TransportAntipode
public import CatLib.HopfAlgebra.QuasiRep.FiniteAntipode
public import CatLib.HopfAlgebra.QuasiGauge

/-! # Transporting the associator in the commutative case

A bialgebra isomorphism pulls the scalar cocycle back along the induced
isomorphism of character groups. The quasi-antipode then transports along
the same change of coordinates. The gauge tensor is the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra.Character
open TensorProduct FiniteFunctions
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] (e : A ≃ₐc[k] B)
local notation "E" => e.toAlgEquiv
local notation "T₃" X:max => X ⊗[k] (X ⊗[k] X)

/-- Reindex all three tensor legs along an algebra isomorphism. -/
def reindex : T₃ A ≃ₐ[k] T₃ B :=
  Algebra.TensorProduct.congr (E) (Algebra.TensorProduct.congr (E) (E))

theorem reindex_eval (a b c : WithConv (B →ₐ[k] k)) (t : T₃ A) :
    eval₃ a b c (reindex e t) =
      eval₃ (pullback e a) (pullback e b) (pullback e c) t := by
  induction t with
  | add _ _ h j => simp only [map_add, h, j]
  | tmul x y =>
    induction y with
    | add _ _ h j => simp only [tmul_add, map_add, h, j]
    | tmul _ _ => rfl

theorem reindex_inv (t : T₃ B) : reindex e (reindex e.symm t) = t := by
  induction t with
  | add _ _ h j => simp only [map_add, h, j]
  | tmul x y =>
    induction y with
    | add _ _ h j => simp only [tmul_add, map_add, h, j]
    | tmul y z =>
      change e (e.symm x) ⊗ₜ[k] (e (e.symm y) ⊗ₜ[k] e (e.symm z)) = _
      simp

variable [FiniteDimensional k A] [CharZero k] [IsAlgClosed k]

include e in
theorem transport (Q : QuasiBialgebra k B) (hQ : Q.IsQuasiHopf)
    (hΔ : Q.delta = Bialgebra.comulAlgHom k B)
    (hε : Q.counit = Bialgebra.counitAlgHom k B) :
    ∃ R : QuasiBialgebra k A, R.IsQuasiHopf ∧ R.delta = Bialgebra.comulAlgHom k A ∧
      R.counit = Bialgebra.counitAlgHom k A ∧ Nonempty (R.GaugeEquiv Q) := by
  let φ := Units.map (reindex e.symm).toMonoidHom Q.associator
  let f := pullback e.symm
  have coef (a b c : WithConv (A →ₐ[k] k)) :
      coefficients φ a b c = coefficients Q.associator (f a) (f b) (f c) :=
    Units.ext (reindex_eval e.symm a b c Q.associator.val)
  have pent : IsAssociatorCocycle (coefficients φ) := by
    intro a b c d
    simp only [coef, map_mul]
    exact scalar_pentagon Q hΔ _ _ _ _
  have unit (a b) : coefficients φ a 1 b = 1 := by
    rw [coef, map_one]
    exact scalar_unit Q hε _ _
  let R := withAssociator φ pent unit
  have ec (x : A) : Q.counit ((E) x) = R.counit x := by
    rw [hε]
    exact CoalgHomClass.counit_comp_apply e x
  have ed (x : A) :
      TensorProduct.map (E).toLinearMap (E).toLinearMap (R.delta x) = Q.delta ((E) x) := by
    rw [hΔ]
    exact CoalgHomClass.map_comp_comul_apply e x
  have et : TensorProduct.map (E).toLinearMap (TensorProduct.map (E).toLinearMap (E).toLinearMap)
      R.associator.val = Q.associator.val := reindex_inv e _
  obtain ⟨s, _⟩ := hQ
  exact ⟨R, (s.pullback (Q := R) (E) ec ed et).isQuasiHopf, rfl, rfl,
    ⟨GaugeEquiv.ofAlgEquiv R Q (E) ec ed et⟩⟩

end CatLib.QuasiBialgebra.Character
