/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:17:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.CoefficientVanishing
public import CatLib.HopfAlgebra.CoendCoalgebra

/-! # Invariant subspaces of an exact fiber functor

A point of a fiber has a smallest supporting image. A covector vanishing on
its orbit under all natural endomorphisms has zero matrix coefficient, so it
vanishes on this entire image. A maximal image in an invariant subspace then
contains the supporting image of every point of the subspace.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient

open CategoryTheory Limits Module
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  (F : C ⥤ ModuleCat.{u} k) [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
  [HasCoend (bifunctor F)] [∀ X, FiniteDimensional k (F.obj X)]
  [HasColimit (pointedDual F)] [PreservesColimit (pointedDual F) (forget (ModuleCat k))]

/-- Find a single image inside W containing the given point. -/
theorem image_of_invariant_point (X : C) (W : Submodule k (F.obj X))
    (stable : ∀ (a : CategoryTheory.End F) (x : F.obj X), x ∈ W → (a.asHom.app X).hom x ∈ W)
    (x : F.obj X) (hx : x ∈ W) :
    ∃ (Z : C) (f : Z ⟶ X), x ∈ LinearMap.range (F.map f).hom ∧
      LinearMap.range (F.map f).hom ≤ W := by
  let S : Set (Submodule k (F.obj X)) :=
    {U | ∃ (Z : C) (f : Z ⟶ X) (z : F.obj Z),
      (F.map f).hom z = x ∧ LinearMap.range (F.map f).hom = U}
  have ne : S.Nonempty := ⟨_, X, 𝟙 X, x, by simp, rfl⟩
  obtain ⟨U, ⟨Z, f, z, hz, rfl⟩, minimal⟩ := wellFounded_lt.has_min S ne
  refine ⟨Z, f, ⟨z, hz⟩, ?_⟩
  intro y hy
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W y).mp
  intro φ hφ
  have zero : coeff F Z ((F.map f).hom.dualMap φ) z = 0 := by
    rw [relation, hz]
    apply evaluate_ext
    intro a
    rw [evaluate_coeff, map_zero]
    exact (W.mem_dualAnnihilator φ).mp hφ _ (stable a x hx)
  obtain ⟨T, t, g, hg, hzero⟩ := (coeff_eq_zero_iff F _ _ _).mp zero
  have mem : LinearMap.range (F.map (g ≫ f)).hom ∈ S :=
    ⟨T, g ≫ f, t, by rw [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hg, hz], rfl⟩
  have le : LinearMap.range (F.map (g ≫ f)).hom ≤ LinearMap.range (F.map f).hom := by
    rw [F.map_comp, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _
  have eq := le.eq_of_not_lt (minimal _ mem)
  rw [← eq, F.map_comp, ModuleCat.hom_comp] at hy
  obtain ⟨v, rfl⟩ := hy
  exact LinearMap.congr_fun hzero v

/-- A finite-dimensional invariant subspace is itself the image of one morphism. -/
theorem image_of_invariant (X : C) (W : Submodule k (F.obj X))
    (stable : ∀ (a : CategoryTheory.End F) (x : F.obj X), x ∈ W → (a.asHom.app X).hom x ∈ W) :
    ∃ (Z : C) (f : Z ⟶ X), LinearMap.range (F.map f).hom = W := by
  let S : Set (Submodule k (F.obj X)) :=
    {U | U ≤ W ∧ ∃ (Z : C) (f : Z ⟶ X), LinearMap.range (F.map f).hom = U}
  obtain ⟨Y, g, _, hg⟩ := image_of_invariant_point F X W stable 0 W.zero_mem
  have ne : S.Nonempty := ⟨_, hg, Y, g, rfl⟩
  obtain ⟨U, ⟨hle, Z, f, rfl⟩, maximal⟩ := wellFounded_gt.has_min S ne
  refine ⟨Z, f, le_antisymm hle ?_⟩
  intro x hx
  obtain ⟨T, p, ⟨v, rfl⟩, hp⟩ := image_of_invariant_point F X W stable x hx
  let q := biprod.desc f p
  have mem : LinearMap.range (F.map q).hom ∈ S := by
    refine ⟨?_, Z ⊞ T, q, rfl⟩
    rintro _ ⟨w, rfl⟩
    unfold q
    rw [biprod.desc_eq, F.map_add, F.map_comp, F.map_comp]
    exact W.add_mem (hle ⟨(F.map biprod.fst).hom w, rfl⟩) (hp ⟨(F.map biprod.snd).hom w, rfl⟩)
  have le : LinearMap.range (F.map f).hom ≤ LinearMap.range (F.map q).hom := by
    rintro _ ⟨u, rfl⟩
    refine ⟨(F.map biprod.inl).hom u, ?_⟩
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp]
    simp [q]
  rw [le.eq_of_not_lt (maximal _ mem)]
  refine ⟨(F.map biprod.inr).hom v, ?_⟩
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp]
  simp [q]

end CatLib.MatrixCoefficient
