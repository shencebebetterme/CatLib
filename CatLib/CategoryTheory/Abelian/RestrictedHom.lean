/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:18:24 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.BasicFiber
public import CatLib.CategoryTheory.Abelian.EssentialQuotient
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Restricting a representable functor to a linear length category

For an exact embedding J into an abelian category D, Hom(P,J(-)) carries
scalars from the source. We need no linearity on D. In particular we can
use Mathlib's ordinary ind-completion of the opposite category.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits Opposite

universe u
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    {D : Type*} [Category.{u} D] [Abelian D] (J : C ⥤ D) [J.Additive] (P : D)

namespace RestrictedHom

/-- Scalars act through the image of the scalar endomorphisms. -/
@[instance_reducible] def scalarModule (X : C) : Module k (P ⟶ J.obj X) where
  smul a f := f ≫ J.map (a • 𝟙 X)
  one_smul f := by
    change f ≫ J.map ((1 : k) • 𝟙 X) = f
    simp
  mul_smul a b f := by
    change f ≫ J.map ((a * b) • 𝟙 X) =
      (f ≫ J.map (b • 𝟙 X)) ≫ J.map (a • 𝟙 X)
    simp [← J.map_comp, Linear.comp_smul, mul_smul]
  smul_zero a := zero_comp
  smul_add a f g := Preadditive.add_comp _ _ _ f g (J.map (a • 𝟙 X))
  add_smul a b f := by
    change f ≫ J.map ((a + b) • 𝟙 X) = f ≫ J.map (a • 𝟙 X) + f ≫ J.map (b • 𝟙 X)
    simp [add_smul, Preadditive.comp_add]
  zero_smul f := by
    change f ≫ J.map ((0 : k) • 𝟙 X) = 0
    simp

attribute [local instance] scalarModule

/-- A covariant Hom functor with scalars induced from the source. -/
def functor : C ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k (P ⟶ J.obj X)
  map {X Y} f := ModuleCat.ofHom {
    toFun g := g ≫ J.map f
    map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
    map_smul' := by
      intro a g
      change (g ≫ J.map (a • 𝟙 X)) ≫ J.map f = (g ≫ J.map f) ≫ J.map (a • 𝟙 Y)
      simp [← J.map_comp, Linear.smul_comp, Linear.comp_smul] }
  map_id X := by ext; simp
  map_comp f g := by ext; simp

instance : (functor k J P).Additive where
  map_add := by
    intro X Y f g
    ext x
    change P ⟶ J.obj X at x
    change x ≫ J.map (f + g) = x ≫ J.map f + x ≫ J.map g
    simp [Preadditive.comp_add]

instance : (functor k J P).Linear k where
  map_smul := by
    intro X Y f a
    ext x
    change P ⟶ J.obj X at x
    change x ≫ J.map (a • f) = (x ≫ J.map f) ≫ J.map (a • 𝟙 Y)
    simp [← J.map_comp, Linear.comp_smul]

instance [PreservesFiniteLimits J] : PreservesFiniteLimits (functor k J P) := by
  have : PreservesFiniteLimits (functor k J P ⋙ forget _) :=
    inferInstanceAs (PreservesFiniteLimits (J ⋙ coyoneda.obj (op P)))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget _)

instance [PreservesFiniteLimits J] [PreservesFiniteColimits J] [Projective P] :
    PreservesFiniteColimits (functor k J P) := by
  have : (functor k J P).PreservesEpimorphisms := by
    constructor
    intro X Y f hf
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    exact ⟨Projective.factorThru x (J.map f), Projective.factorThru_comp x (J.map f)⟩
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (functor k J P)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end RestrictedHom

namespace SimpleLine

variable {k} (F : C ⥤ ModuleCat.{u} k)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (lines : ∀ X : C, [Simple X] → Module.finrank k (F.obj X) = 1)

omit [Linear k C]

/-- A finite composition series reduces finite-dimensionality to simples. -/
theorem finite_of_simple (fd : ∀ X : C, [Simple X] → FiniteDimensional k (F.obj X)) {X : C} (h : HasFiniteLength X) : FiniteDimensional k (F.obj X) := by
  obtain ⟨s⟩ := h
  induction s with
  | zero z =>
    let := ModuleCat.isZero_iff_subsingleton.mp (F.map_isZero z)
    infer_instance
  | snoc S hs hS _ ih =>
    let : Module.Finite k (S.map F).X₁ := ih
    let : Module.Finite k (S.map F).X₃ := fd S.X₃
    have e := hs.map_of_exact F
    exact Module.Finite.of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp e.exact)
      ((ModuleCat.epi_iff_surjective _).mp e.epi_g)

/-- Nonzero images contain simple subobjects, which F cannot kill. -/
theorem faithful_of_simple [F.Additive] (nzF : ∀ X : C, [Simple X] → Nontrivial (F.obj X)) (length : ∀ X : C, HasFiniteLength X) : F.Faithful where
  map_injective := by
    intro X Y f g h
    by_contra ne
    let a := f - g
    have ha : a ≠ 0 := sub_ne_zero.mpr ne
    have nz : ¬ IsZero (Abelian.image a) := fun z =>
      ha (by rw [← Abelian.image.fac a, z.eq_of_tgt (Abelian.factorThruImage a) 0, zero_comp])
    obtain ⟨S,s,i,mi⟩ := (length _).exists_simple_mono nz
    have e : F.map a = 0 := by simp [a, h]
    rw [← Abelian.image.fac a, F.map_comp] at e
    have z : 𝟙 (F.obj (Abelian.image a)) = 0 :=
      (cancel_epi (F.map (Abelian.factorThruImage a))).mp
        ((cancel_mono (F.map (Abelian.image.ι a))).mp (by simp [e]))
    have zs : 𝟙 (F.obj S) = 0 := (cancel_mono (F.map i)).mp (by
      simpa using congrArg (fun r => F.map i ≫ r) z)
    have := nzF S
    obtain ⟨x,hx⟩ := exists_ne (0 : F.obj S)
    exact hx (congrArg (fun f : F.obj S ⟶ F.obj S => f.hom x) zs)

include lines

/-- If F takes simples to lines, a composition series gives finite-dimensional values. -/
theorem finite {X : C} (h : HasFiniteLength X) : FiniteDimensional k (F.obj X) :=
  finite_of_simple F (fun S _ => Module.finite_of_finrank_eq_succ (lines S)) h

/-- An exact additive functor taking simples to lines is faithful. -/
theorem faithful [F.Additive] (length : ∀ X : C, HasFiniteLength X) : F.Faithful := by
  apply faithful_of_simple F _ length
  intro S s
  have := Module.finite_of_finrank_eq_succ (lines S)
  exact Module.finrank_pos_iff.mp (by rw [lines]; exact Nat.zero_lt_one)

end SimpleLine
end CatLib
