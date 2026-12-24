/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:11:51 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.CancelCopies
public import CatLib.HopfAlgebra.FiniteModuleRep.Free
public import CatLib.HopfAlgebra.FiniteModuleRep.RingCategory

/-! # Cancelling a positive number of copies of a finite-dimensional module -/

@[expose] public section
namespace CatLib.FiniteModuleRep
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k A : Type*) [Field k] [Ring A] [Algebra k A]
    (M : Type*) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [FiniteDimensional k M]

theorem exists_model : ∃ (X : FiniteModuleRep k A) (u : X.V ≃ₗ[k] M),
    ∀ a x, u (X.ρ a x) = a • u x := by
  let b := (Module.finBasis k M).equivFun
  let X : FiniteModuleRep k A :=
    { V := ModuleCat.of k (Fin (Module.finrank k M) → k)
      ρ := (b.conjAlgEquiv k).toAlgHom.comp (Algebra.lsmul k k M) }
  exact ⟨X,b.symm,fun a x => b.symm_apply_apply _⟩

variable {A M} {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    [FiniteDimensional k N]

include k in
theorem cancel_copies {d : ℕ} (hd : 0 < d)
    (e : (Fin d → M) ≃ₗ[A] (Fin d → N)) : Nonempty (M ≃ₗ[A] N) := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have h : IsFiberFunctorBase k (forget k A) :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance,fun X => X.finite⟩
  let := h.locallyFinite
  obtain ⟨X,u,hu⟩ := exists_model k A M
  obtain ⟨Y,v,hv⟩ := exists_model k A N
  let P := ⨁ fun _ : Fin d => X
  let Q := ⨁ fun _ : Fin d => Y
  let r : P.V ≃ₗ[k] (Fin d → M) := (sumCoordinates k (Y := X) (n := d) (Iso.refl P)).trans
    (LinearEquiv.piCongrRight fun _ => u)
  let s : Q.V ≃ₗ[k] (Fin d → N) := (sumCoordinates k (Y := Y) (n := d) (Iso.refl Q)).trans
    (LinearEquiv.piCongrRight fun _ => v)
  have hr (a : A) (x : P.V) : r (P.ρ a x) = a • r x := by
    ext i
    simp only [r,LinearEquiv.trans_apply,LinearEquiv.piCongrRight_apply,
      sumCoordinates_action,hu,Pi.smul_apply]
  have hs (a : A) (x : Q.V) : s (Q.ρ a x) = a • s x := by
    ext i
    simp only [s,LinearEquiv.trans_apply,LinearEquiv.piCongrRight_apply,
      sumCoordinates_action,hv,Pi.smul_apply]
  let t := (r.trans (e.restrictScalars k)).trans s.symm
  have eq (a : A) (x : P.V) : t (P.ρ a x) = Q.ρ a (t x) := by
    apply s.injective
    rw [hs]
    change s (s.symm (e (r (P.ρ a x)))) = a • s (s.symm (e (r x)))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hr,map_smul]
  let i : P ≅ Q := isoMk t.toModuleIso eq
  obtain ⟨j⟩ := HasFiniteLength.cancel_copies (LocallyFinite.finite_length (k := k) X)
    (LocallyFinite.finite_length (k := k) Y) (D := Fin d) i
  let l := (u.symm.trans ((forget k A).mapIso j).toLinearEquiv).trans v
  refine ⟨{ l.toAddEquiv with map_smul' := ?_ }⟩
  intro a x
  obtain ⟨y,rfl⟩ := u.surjective x
  change v (j.hom.hom.hom (u.symm (a • u y))) = a • v (j.hom.hom.hom (u.symm (u y)))
  rw [← hu,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,j.hom.comm,hv]

end CatLib.FiniteModuleRep
