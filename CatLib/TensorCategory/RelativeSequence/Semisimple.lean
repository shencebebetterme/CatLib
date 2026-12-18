/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:56:20 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Dominance
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.TensorCategory.Module.MoritaSecondDual

/-! # Semisimplicity of extensions with semisimple ends -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}

variable [i.Full]

omit [IsAlgClosed k] [IsTensorFunctor k i] in
include k in
private theorem projective_unit_of_image [Projective (𝟙_ A)] {X : B} [Projective X]
    (h : i.essImage X) (p : 𝟙_ B ⟶ X) (hp : p ≠ 0) : Projective (𝟙_ B) := by
  obtain ⟨U,⟨e⟩⟩ := h
  let u := Functor.Monoidal.εIso i
  obtain ⟨a,ha⟩ := i.map_surjective (u.inv ≫ p ≫ e.inv)
  have nz : a ≠ 0 := by
    intro z
    rw [z,i.map_zero] at ha
    apply hp
    apply (cancel_epi u.inv).mp
    apply (cancel_mono e.inv).mp
    rw [Category.assoc,ha.symm,comp_zero,zero_comp]
  let := RingCategory.simpleUnit (C := A) k
  let := mono_of_nonzero_from_simple nz
  let := injective_of_projective (𝟙_ A)
  let r : Retract (𝟙_ A) U :=
    ⟨a,Injective.factorThru (𝟙 _) a,Injective.comp_factorThru ..⟩
  let := Projective.of_iso e.symm (inferInstanceAs (Projective X))
  exact Projective.of_iso u.symm (r.map i).projective

omit [IsAlgClosed k] [IsTensorFunctor k i] [MonoidalLeftAction A M] [LinearModuleCategory A M k] in
/-- Etingof–Gelaki, Theorem 3.8. The internal end of a nonzero
projective in the unit slice is projective. Inside the semisimple kernel
it contains the unit as a retract. -/
theorem Closed.fusion (h : Closed i T) (nz : ∃ m : M, ¬ IsZero m)
    (a : IsFusionCategory k A) (c : IsFusionCategory k C) : IsFusionCategory k B := by
  obtain ⟨m,hm⟩ := nz
  let q := Projective.over m
  have hq : ¬ IsZero q := fun z => hm (IsZero.of_epi (Projective.π m) z)
  let V := (slice T).obj q
  let : Projective (𝟙_ A) := (projective_unit_iff_semisimple k).mpr a.semisimple
  let : Projective (𝟙_ C) := (projective_unit_iff_semisimple k).mpr c.semisimple
  let v : Projective V := T.projective (𝟙_ C) q
  choose H t using fun n : N => exists_rep (C := B) k V n
  let u := fun n => (t n).some
  have pr := moduleFunctor_preservesProjectives k (regularExactModuleAction B) (moduleFunctor u)
  let : Projective (H V) := pr.projective_obj v
  let E := actingHomEquiv (u V) (𝟙_ B)
  let p := E.symm (λₗ[B] V).hom
  have hp : p ≠ 0 := by
    let : (actionRight B V).Additive := Functor.additive_of_preserves_binary_products _
    intro z
    unfold p at z
    have eq : (λₗ[B] V).hom = 0 := by
      rw [← E.apply_symm_apply (λₗ[B] V).hom,z]
      exact homEquiv_zero _
    exact slice_nonzero (T := T) hq (IsZero.of_epi_eq_zero (λₗ[B] V).hom eq)
  have unit := projective_unit_of_image (k := k) (h q hq q _ (u V)) p hp
  exact { semisimple := (projective_unit_iff_semisimple k).mp unit }

end RelativeSequence
end CatLib
