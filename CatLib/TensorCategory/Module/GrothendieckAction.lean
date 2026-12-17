/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:27:53 +08:00
-/
module

public import CatLib.TensorCategory.Module.Reachability
public import CatLib.TensorCategory.GrothendieckBasis
public import CatLib.FusionRing.BasedExamples

/-! # The positive Grothendieck module of a module category (EGNO §7.7)

The action matrices record all Jordan–Hölder multiplicities. The acting
category and its module category may both have infinitely many simple
classes. No projectives or splitting fields enter the construction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k]

section Functor

variable {M N : Type*} [Category* M] [Category* N] [Abelian M] [Abelian N]
    [Linear k M] [LocallyFinite k M] [Linear k N] [LocallyFinite k N]

/-- A composition multiplicity in the Grothendieck group of a locally
finite category, with no tensor structure required. -/
theorem objectGrothendieckClass_count {X : M} (s : ObjectCompositionSeries X) (i : SimpleClass M) :
    objectGrothendieckClass k X i = (s.factors.count i : ℤ) := by
  rw [objectGrothendieckClass_eq k s]
  induction s with
  | zero => simp [ObjectCompositionSeries.toGrothendieckGroup, ObjectCompositionSeries.factors]
  | snoc S ex simple prev ih =>
    by_cases h : SimpleClass.of S.X₃ = i
    · simp [ObjectCompositionSeries.factors, h, ih, add_comm]
    · simp [ObjectCompositionSeries.factors, Ne.symm h, ih]

/-- Extend the classes of images of simples linearly. -/
def GrothendieckGroup.map (F : M ⥤ N) : GrothendieckGroup M →ₗ[ℤ] GrothendieckGroup N :=
  Finsupp.linearCombination ℤ fun i : SimpleClass M => objectGrothendieckClass k (F.obj i.rep)

/-- Exactness makes the extension compute the image of every object class. -/
theorem GrothendieckGroup.map_class (F : M ⥤ N) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : M) :
    GrothendieckGroup.map k F (objectGrothendieckClass k X) =
      objectGrothendieckClass k (F.obj X) := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  induction s with
  | zero h =>
    rw [objectGrothendieckClass_zero k h, map_zero]
    exact (objectGrothendieckClass_zero k (F.map_isZero h)).symm
  | snoc S h simple prev ih =>
    have add := objectGrothendieckClass_shortExact k (S.map F) (h.map_of_exact F)
    change objectGrothendieckClass k (F.obj S.X₂) =
      objectGrothendieckClass k (F.obj S.X₁) + objectGrothendieckClass k (F.obj S.X₃) at add
    rw [objectGrothendieckClass_shortExact k S h, map_add, ih, add,
      objectGrothendieckClass_simple k S.X₃]
    congr 1
    simp only [GrothendieckGroup.map, Finsupp.linearCombination_single, one_smul]
    exact objectGrothendieckClass_iso k (F.mapIso (SimpleClass.repOfIso S.X₃))

end Functor

namespace LinearModuleCategory

variable (C M : Type*) [Category* C] [Category* M] [Abelian C] [Abelian M]
  [Linear k C] [Linear k M] [MonoidalCategory C] [RigidCategory C]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k]

local notation "K" => GrothendieckGroup M
local notation "cl" => objectGrothendieckClass k

/-- The operator on the Grothendieck group induced by a single acting object. -/
def actionOperator (X : C) : Module.End ℤ K :=
  GrothendieckGroup.map k (actionLeft M X)

variable {C M}

/-- The action is exact in the module variable by the two dual adjunctions. -/
theorem actionOperator_class (X : C) (Y : M) :
    actionOperator k C M X (cl Y) = cl (X ⊙ₗ Y) := by
  obtain ⟨_, _⟩ := actionLeft_exact (M := M) X
  exact GrothendieckGroup.map_class k (actionLeft M X) Y

variable (C M)

/-- The integral action of the Grothendieck ring on the Grothendieck group. -/
def representation : GrothendieckRing C →+* Module.End ℤ K :=
  GrothendieckRing.lift (actionOperator k C M) (by
    intro X Y e
    apply objectGrothendieckClass_ext k
    intro Z
    rw [actionOperator_class, actionOperator_class]
    exact objectGrothendieckClass_iso k ((actionRight C Z).mapIso e)) (by
    intro S h
    apply objectGrothendieckClass_ext k
    intro Z
    rw [LinearMap.add_apply, actionOperator_class, actionOperator_class, actionOperator_class]
    exact objectGrothendieckClass_shortExact k (S.map (actionRight C Z))
      (h.map_of_exact (actionRight C Z))) (by
    intro X Y
    apply objectGrothendieckClass_ext k
    intro Z
    rw [Module.End.mul_apply, actionOperator_class, actionOperator_class, actionOperator_class]
    exact objectGrothendieckClass_iso k (αₗ X Y Z)) (by
    apply objectGrothendieckClass_ext k
    intro X
    rw [Module.End.one_apply, actionOperator_class]
    exact objectGrothendieckClass_iso k (λₗ[C] X))

/-- The left `Gr(C)`-module `Gr(M)`, suitable for use as a local instance. -/
abbrev grothendieckModule : Module (GrothendieckRing C) K :=
  Module.compHom K (representation k C M)

variable {C M}

@[simp] theorem representation_of (X : C) :
    representation k C M (GrothendieckRing.of X) = actionOperator k C M X :=
  GrothendieckRing.lift_of ..

/-- A matrix entry of the representation is exactly a composition multiplicity. -/
theorem representation_entry (X : C) (j l : SimpleClass M)
    (s : ObjectCompositionSeries (X ⊙ₗ j.rep)) :
    representation k C M (GrothendieckRing.of X) (Finsupp.single j 1) l =
      (s.factors.count l : ℤ) := by
  rw [representation_of]
  simp only [actionOperator, GrothendieckGroup.map, Finsupp.linearCombination_single, one_smul]
  exact objectGrothendieckClass_count k s l

/-- Reading the support of an action matrix recovers the subquotient relation. -/
theorem representation_entry_ne_zero_iff (X : C) (j l : SimpleClass M) :
    representation k C M (GrothendieckRing.of X) (Finsupp.single j 1) l ≠ 0 ↔
      IsSubquotientOf l.rep (X ⊙ₗ j.rep) := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) (X ⊙ₗ j.rep)
  rw [representation_entry k X j l s, ← s.mem_factors_iff_isSubquotientOf k l]
  simp

variable (C M) [MonoidalPreadditive C] [IsMultitensorCategory k C]

/-- The simple classes of `M` form a positive module basis over `Gr(C)`. -/
def positiveModuleBasis :
    letI := grothendieckModule k C M
    PositiveModuleBasis (GrothendieckRing.compositionPositiveBasis (C := C) k)
      (SimpleClass M) K := by
  letI := grothendieckModule k C M
  refine ⟨⟨LinearEquiv.refl ℤ K⟩, ?_⟩
  intro i j l
  change 0 ≤ representation k C M (GrothendieckRing.compositionBasis k i) (Finsupp.single j 1) l
  rw [GrothendieckRing.compositionBasis_apply, representation_entry k _ _ _
    (LocallyFinite.finite_length (k := k) _).some]
  exact Int.natCast_nonneg _

variable {C M}

include k in
/-- It suffices to translate by a simple object to see any given reachable factor. -/
theorem reachable_iff_exists_simple (j l : SimpleClass M) :
    ActionReachable C j l ↔ ∃ i : SimpleClass C, IsSubquotientOf l.rep (i.rep ⊙ₗ j.rep) := by
  refine ⟨?_, fun ⟨i, hi⟩ => ⟨i.rep, hi⟩⟩
  rintro ⟨X, hx⟩
  let entry : GrothendieckRing C →+ ℤ :=
    { toFun := fun r => representation k C M r (Finsupp.single j 1) l
      map_zero' := by simp
      map_add' := by intros; simp }
  by_contra! h
  have he : entry.toIntLinearMap = 0 := by
    apply (GrothendieckRing.compositionBasis k).ext
    intro i
    rw [GrothendieckRing.compositionBasis_apply]
    exact not_ne_iff.mp (mt (representation_entry_ne_zero_iff k i.rep j l).mp (h i))
  exact (representation_entry_ne_zero_iff k X j l).mpr hx
    (DFunLike.congr_fun he (GrothendieckRing.of X))

/-- An action coefficient in the positive basis is nonzero precisely
when the indicated simple is a composition factor of the translate. -/
theorem positiveModuleBasis_entry_ne_zero_iff (i : SimpleClass C) (j l : SimpleClass M) :
    letI := grothendieckModule k C M
    let N := positiveModuleBasis k C M
    N.basis.repr ((GrothendieckRing.compositionPositiveBasis k).basis i • N.basis j) l ≠ 0 ↔
      IsSubquotientOf l.rep (i.rep ⊙ₗ j.rep) := by
  change representation k C M (GrothendieckRing.compositionBasis k i) (Finsupp.single j 1) l ≠ 0 ↔ _
  rw [GrothendieckRing.compositionBasis_apply, representation_entry_ne_zero_iff]

/-- EGNO 7.7.2 in terms of the orbit criterion of EGNO 7.6.7.
No finiteness assumption on the simple classes is needed. -/
theorem irreducible_of_reachable (reach : ∀ i j : SimpleClass M, ActionReachable C i j) :
    letI := grothendieckModule k C M
    (positiveModuleBasis k C M).IsIrreducible := by
  intro s hs stable
  obtain ⟨j, hj⟩ := hs
  apply Set.eq_univ_of_forall
  intro l
  obtain ⟨i, hi⟩ := (reachable_iff_exists_simple (C := C) k j l).mp (reach j l)
  exact stable i j hj l ((positiveModuleBasis_entry_ne_zero_iff k i j l).mpr hi)

/-- Conversely, the orbit of any simple class is stable under the action.
Thus irreducibility and transitivity agree even without exactness of the
module category in the sense of EGNO §7.5. -/
theorem irreducible_iff_reachable :
    letI := grothendieckModule k C M
    (positiveModuleBasis k C M).IsIrreducible ↔
      ∀ i j : SimpleClass M, ActionReachable C i j := by
  refine ⟨?_, irreducible_of_reachable k⟩
  intro hirr i j
  have hu := hirr {l | ActionReachable C i l} ⟨i, ActionReachable.refl i⟩ (by
    intro X a ha b hb
    exact ActionReachable.trans ha ⟨X.rep, (positiveModuleBasis_entry_ne_zero_iff k X a b).mp hb⟩)
  exact Set.eq_univ_iff_forall.mp hu j

include k in
/-- A single orbit is finite if the acting category has only finitely many
simple classes. No global finiteness of the module category is assumed. -/
theorem finite_reachable [Finite (SimpleClass C)] (j : SimpleClass M) :
    Set.Finite {l : SimpleClass M | ActionReachable C j l} := by
  let s := fun i : SimpleClass C =>
    (LocallyFinite.finite_length (k := k) (i.rep ⊙ₗ j.rep)).some
  refine (Set.finite_iUnion (fun i => (s i).factors.toFinset.finite_toSet)).subset ?_
  intro l hl
  obtain ⟨i, hi⟩ := (reachable_iff_exists_simple (C := C) k j l).mp hl
  exact Set.mem_iUnion.mpr ⟨i, Multiset.mem_toFinset.mpr
    (((s i).mem_factors_iff_isSubquotientOf k l).mpr hi)⟩

end LinearModuleCategory
end CatLib
