/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:07:11 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.Finite

/-! # Generating sums from a separator over a commutative ring

Only maps out of the chosen separator need be finitely generated.
The proof works with any spanning family, including the empty one.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
variable (k : Type*) [CommRing k] {C D : Type*} [Category* C] [Category* D]
  [Abelian C] [Abelian D] [Linear k D]

open Opposite
attribute [local instance] Abelian.hasFiniteBiproducts
variable [Linear k C] (P : C)

include k in
theorem generates [∀ X, Module.Finite k (P ⟶ X)] (sep : IsSeparator P) :
    GeneratesByFiniteSums P := by
  classical
  intro X
  obtain ⟨n, s, h⟩ := Module.Finite.exists_fin (R := k) (M := P ⟶ X)
  refine ⟨n, biproduct.desc (f := fun _ : Fin n => P) s, ?_⟩
  apply Preadditive.epi_of_cancel_zero
  intro Y f z
  apply (Preadditive.isSeparator_iff P).mp sep
  intro x
  have hx : x ∈ Submodule.span k (Set.range s) := h.symm ▸ (Submodule.mem_top : x ∈ ⊤)
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    simpa only [biproduct.ι_desc_assoc, comp_zero] using
      (biproduct.ι (fun _ : Fin n => P) i ≫= z)
  | zero => simp
  | add _ _ _ _ hx hy => rw [Preadditive.add_comp, hx, hy, zero_add]
  | smul r _ _ hx => rw [Linear.smul_comp, hx, smul_zero]

include k in
theorem cogenerates [∀ X, Module.Finite k (X ⟶ P)] (sep : IsCoseparator P) :
    GeneratesByFiniteSums (op P) := by
  have (X : Cᵒᵖ) : Module.Finite k (op P ⟶ X) := by
    let e : (X.unop ⟶ P) →ₗ[k] (op P ⟶ X) :=
      ⟨⟨Quiver.Hom.op, by intros; rfl⟩, by intros; rfl⟩
    exact Module.Finite.of_surjective e (fun f => ⟨f.unop, rfl⟩)
  exact generates k _ ((isSeparator_op_iff P).mpr sep)

variable (H : C ⥤ D) [H.Additive]

/-- Davydov, Proposition 1 for a projective separator with finite Hom modules. -/
def separatorEquiv [Projective P] [PreservesFiniteColimits H]
    [∀ X, Module.Finite k (P ⟶ X)] (p : IsSeparator P) : End H ≃ₐ[k] commutant k H P :=
  finiteEquiv k P H (generates k P p)

/-- Its dual for a left exact functor. -/
def coseparatorEquiv [Injective P] [PreservesFiniteLimits H]
    [∀ X, Module.Finite k (X ⟶ P)] (p : IsCoseparator P) : End H ≃ₐ[k] commutant k H P :=
  cofiniteEquiv k P H (cogenerates k P p)

end CatLib.Endomorphisms
