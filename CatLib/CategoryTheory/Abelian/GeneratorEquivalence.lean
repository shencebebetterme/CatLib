/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:19:59 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.GeneratorComparison
public import CatLib.CategoryTheory.Abelian.BalancedTensorFunctor

/-! # Detecting equivalences on a projective generator

A right exact linear functor which takes a projective generator to
a projective generator is an equivalence if it induces an isomorphism
of their endomorphism algebras. Its inverse is the Eilenberg–Watts
extension of the inverse map on endomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorPresentation
open CategoryTheory Category Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {P : C} [Projective P] (p : GeneratesByFiniteSums P)
    (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

include p in
/-- An isomorphism at a projective generator extends whenever it intertwines
the two endomorphism actions. -/
theorem nonempty_iso_of_generator (G : C ⥤ D) [G.Additive] [PreservesFiniteColimits G]
    (a : F.obj P ≅ G.obj P) (h : ∀ t : P ⟶ P, F.map t ≫ a.hom = a.hom ≫ G.map t) :
    Nonempty (F ≅ G) := by
  obtain ⟨s, e, -⟩ := existsUnique_natTrans P p a.hom h
  let : IsIso (s.app P) := e.symm ▸ a.isIso_hom
  let := isIso_of_generator p s
  exact ⟨asIso s⟩

include p in
theorem isEquivalence_of_generator (k : Type*) [Field k] [Linear k C] [Linear k D] [F.Linear k]
    [Projective (F.obj P)] [∀ Y : D, FiniteDimensional k (F.obj P ⟶ Y)]
    (q : GeneratesByFiniteSums (F.obj P)) (h : Function.Bijective (F.map : (P ⟶ P) → _)) :
    F.IsEquivalence := by
  let e := LinearEquiv.ofBijective (F.mapLinearMap k (X := P) (Y := P)) h
  let ρ : LinearEndAction k (F.obj P) P := {
    map := e.symm.toLinearMap
    map_id := e.injective ((e.apply_symm_apply _).trans (F.map_id P).symm)
    map_comp := fun f g => e.injective (by
      change e (e.symm _) = F.map (e.symm f ≫ e.symm g)
      rw [e.apply_symm_apply, F.map_comp]
      exact congrArg₂ (· ≫ ·) (e.apply_symm_apply f).symm (e.apply_symm_apply g).symm) }
  let G := ρ.tensorFunctor
  let u : P ≅ G.obj (F.obj P) := ρ.coefficientIso
  have w (a : F.obj P ⟶ F.obj P) : e.symm a ≫ u.hom = u.hom ≫ G.map a :=
    ρ.coefficientIso_hom_naturality a
  obtain ⟨i⟩ := nonempty_iso_of_generator p (𝟭 C) (F ⋙ G) u fun t =>
    (congrArg (· ≫ u.hom) (e.symm_apply_apply t).symm).trans (w (F.map t))
  obtain ⟨j⟩ := nonempty_iso_of_generator q (𝟭 D) (G ⋙ F) (F.mapIso u) (by
    intro t
    change t ≫ F.map u.hom = F.map u.hom ≫ F.map (G.map t)
    calc
      _ = F.map (e.symm t) ≫ F.map u.hom :=
        congrArg (· ≫ F.map u.hom) (e.apply_symm_apply t).symm
      _ = _ := by rw [← F.map_comp, w, F.map_comp])
  exact Functor.IsEquivalence.mk' G i j.symm

end CatLib.TensorPresentation
