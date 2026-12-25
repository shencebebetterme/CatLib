/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:36:34 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Evaluation
public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Powers


/-! # Component formula for the base change of an ordinary tensor power
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits MonoidalCategory CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [HasFiniteBiproducts D] [HasCokernels D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]
open CatLib.TensorNerve
open scoped TensorProduct

section
variable {A B : D} {M N : ModuleObjects k K D}

omit [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [HasCokernels D]
    [HasFiniteBiproducts D] [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : D, PreservesFiniteColimits (tensorRight X)] [Module.Finite k K]
    [Module.Projective k K] in
theorem transfer (i : A ≅ B) (j : M ≅ N) (q : B ⟶ N.obj)
    (s : B ⟶ B) (t : N ⟶ N) (r : K)
    (e : q ≫ hom t = s ≫ q ≫ (N.ρ r).asHom) :
    (i.hom ≫ q ≫ hom j.inv) ≫ hom (j.hom ≫ t ≫ j.inv) =
      (i.hom ≫ s ≫ i.inv) ≫ (i.hom ≫ q ≫ hom j.inv) ≫ (M.ρ r).asHom := by
  simp only [assoc, hom_comp, i.inv_hom_id_assoc]
  rw [← hom_comp_assoc j.inv j.hom, j.inv_hom_id, hom_id, id_comp,
    ← assoc q, e, assoc, assoc, comm]
end

variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
  [PreservesFiniteColimits F] {n m : ℕ}

/-- The balanced projection on a tuple of images, expressed in the same
left-associated coordinates as the tensor power itself. -/
def powerProjection (X : Fin n → ModuleObjects k K C) :
    (power F n).obj (ground X) ⟶ ((power (lift k K F) n).obj X).obj :=
  (powerIso F n).hom.app (ground X) ≫ F.map (quotient X) ≫
    hom ((powerIso (lift k K F) n).inv.app X)

theorem powerProjection_epi (X : Fin (n+1) → ModuleObjects k K C) :
    Epi (powerProjection k K F X) := by
  have := quotient_epi F X
  have : IsIso (hom ((powerIso (lift k K F) (n+1)).inv.app X)) :=
    inferInstanceAs (IsIso ((forget k K D).map ((powerIso (lift k K F) (n+1)).inv.app X)))
  unfold powerProjection
  infer_instance

/-- The scalar acts on the balancing quotient after applying the original
component of the endomorphism. -/
theorem powerEquiv_app (a : K) (s : End (power F n)) (X : Fin n → ModuleObjects k K C) :
    powerProjection k K F X ≫ hom ((powerEquiv k K F n (a ⊗ₜ[k] s)).asHom.app X) =
      s.asHom.app (ground X) ≫ powerProjection k K F X ≫
        (((power (lift k K F) n).obj X).ρ a).asHom := by
  obtain ⟨t,rfl⟩ := (endPower F n k).surjective s
  rw [powerEquiv_tmul, AlgEquiv.symm_apply_apply, endPower_app, endPower_app]
  exact transfer ((powerIso F n).app (ground X)) ((powerIso (lift k K F) n).app X)
    (F.map (quotient X)) _ _ a (evaluate_word k K F a t X)

end CatLib.ModuleObjects.Density
