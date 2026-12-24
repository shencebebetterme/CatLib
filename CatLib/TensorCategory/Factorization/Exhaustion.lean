/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:23:54 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.InternalProjectives
public import CatLib.TensorCategory.Factorization.IntersectionBound

/-! # Exhaustion by subquotients of pairs

If every object is a subquotient of an ordered product, then each
stable projective cover splits. The two-sided action is exact and the
intersection bound is attained.
-/

@[expose] public section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    (all : ∀ Z, Orbit (k := k) i j Z)

include all

theorem exact_of_exhaustion : TwoSidedExact (k := k) i j := by
  intro U _ V _ Z
  obtain ⟨P,Q,T,q,a,b,hq,stable⟩ := stable_pair_cover k i j Z
  obtain ⟨r,hr⟩ := descend_to_orbit k i j hq stable (all T) (𝟙 T)
  have := hq.epi
  have : Mono q := mono_of_mono_fac hr
  have := isIso_of_mono_of_epi q
  exact projective_of_translate k i j a b (Projective.of_iso (asIso q) hq.projective) U V

theorem dimension_of_exhaustion [i.Full] [j.Full] :
    globalFPDim k A * globalFPDim k C = globalFPDim k B * commonDim k i j :=
  intersection_criterion.2.mpr ⟨exact_of_exhaustion all, fun _ => all _⟩

end CatLib.FiniteFactorization
