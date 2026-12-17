/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Induction
public import CatLib.FusionCategory.Center.FiniteLength
public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv

public import CatLib.TensorCategory.FiniteTensor
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! # Finiteness of the simple objects in the Drinfeld center

Every central simple occurs in a composition series of the induction of some
simple of the base. There are finitely many such series. This argument does
not use semisimplicity of the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CatLib CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- Any nonzero map from a simple into a finite-length object makes that simple
a factor in every chosen composition series for the target. -/
theorem simple_mem_factors_of_map {A : Type*} [Category* A] [Abelian A] {S X : A} [Simple S]
    (s : ObjectCompositionSeries X) (f : S ⟶ X) (hf : f ≠ 0) : SimpleClass.of S ∈ s.factors := by
  induction s with
  | zero h => exact (hf (h.eq_of_tgt _ _)).elim
  | snoc K hK hS prev ih =>
    let := hK.mono_f
    let := hS
    by_cases h : f ≫ K.g = 0
    · let g := hK.exact.lift f h
      have hg : g ≫ K.f = f := hK.exact.lift_f f h
      have hn : g ≠ 0 := by
        intro hz
        exact hf (by simpa only [hz, zero_comp] using hg.symm)
      exact Multiset.mem_cons_of_mem (ih g hn)
    · have := (isIso_iff_nonzero (f ≫ K.g)).mpr h
      exact Multiset.mem_cons.mpr (Or.inl (SimpleClass.of_eq_iff.mpr ⟨asIso (f ≫ K.g)⟩))

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
  [Fintype (SimpleClass C)]

attribute [local instance] Abelian.hasFiniteBiproducts
include k

omit [IsAlgClosed k] in
private theorem maps_to_base_simple (Z : SimpleClass (Center C)) :
    ∃ (i : SimpleClass C) (f : Z.rep.1 ⟶ i.rep), f ≠ 0 := by
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition k Z.rep.1
  by_contra! h
  have he : e.hom = 0 := by
    apply biproduct.hom_ext
    intro j
    exact (h (v j) _).trans zero_comp.symm
  have hid : 𝟙 Z.rep.1 = 0 := by simpa only [he, zero_comp] using e.hom_inv_id.symm
  apply id_nonzero Z.rep
  apply (Center.forget C).map_injective
  rw [(Center.forget C).map_id, (Center.forget C).map_zero]
  exact hid

/-- The center of a fusion category has finitely many simple isomorphism classes. -/
theorem finite_center_simples : Finite (SimpleClass (Center C)) := by
  classical
  let I := (inductionAdjunction (C := C) k).1
  let adj : Center.forget C ⊣ I := (inductionAdjunction k).2
  let series (i : SimpleClass C) := (LocallyFinite.finite_length (k := k) (I.obj i.rep)).some
  let labels := Finset.univ.biUnion (fun i : SimpleClass C => (series i).factors.toFinset)
  have all (Z : SimpleClass (Center C)) : Z ∈ labels := by
    obtain ⟨i, f, hf⟩ := maps_to_base_simple k Z
    let g := (adj.homEquiv (Z.rep) i.rep) f
    have hg : g ≠ 0 := by
      intro hz
      have h := (adj.homEquiv Z.rep i.rep).symm_apply_apply f
      change (Center.forget C).map g ≫ adj.counit.app i.rep = f at h
      exact hf (by simpa only [hz, Functor.map_zero, zero_comp] using h.symm)
    have h := simple_mem_factors_of_map (series i) g hg
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa using h⟩
  exact Finite.of_injective (fun b => (⟨b, all b⟩ : labels)) (fun _ _ h => congrArg Subtype.val h)

/-- The center has enough injectives, since forgetting is faithful and exact and
has a right adjoint. -/
theorem center_enoughInjectives : EnoughInjectives (Center C) := by
  let : EnoughInjectives C := {
    presentation X := by
      let := FusionCategory.projective k X
      let := injective_of_projective X
      exact ⟨{ J := X, f := 𝟙 X }⟩ }
  exact EnoughInjectives.of_adjunction (inductionAdjunction k).2

end CatLib.FusionCenter
