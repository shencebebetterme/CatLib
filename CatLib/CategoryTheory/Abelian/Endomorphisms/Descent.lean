/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:07:47 +08:00
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-! # Descending a transformation from a left adjoint

Davydov, Proposition 1. For an adjunction `L ⊣ U` with faithful `U`,
a transformation on `L` extends uniquely through a right exact source
functor precisely when it commutes with the counit on free objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian C] [Abelian D]
  {L : A ⥤ C} {U : C ⥤ A} {H J : C ⥤ D}

/-- Naturality restricted to the maps `L (U (L V)) ⟶ L V`. -/
def Compatible (a : L ⊣ U) (t : L ⋙ H ⟶ L ⋙ J) : Prop :=
  ∀ V, H.map (a.counit.app (L.obj V)) ≫ t.app V =
    t.app (U.obj (L.obj V)) ≫ J.map (a.counit.app (L.obj V))

omit [Abelian C] [Abelian D] in
theorem compatible_iff (a : L ⊣ U) (t : L ⋙ H ⟶ L ⋙ J) :
    Compatible a t ↔ ∀ {V W}, ∀ f : L.obj V ⟶ L.obj W,
      H.map f ≫ t.app W = t.app V ≫ J.map f := by
  refine ⟨?_, fun h V => h _⟩
  intro h V W f
  let g := a.homEquiv _ _ f
  have e : L.map g ≫ a.counit.app (L.obj W) = f :=
    (a.homEquiv _ _).symm_apply_apply f
  rw [← e, H.map_comp, assoc, h W, ← assoc, J.map_comp]
  exact (congrArg (· ≫ J.map _) (t.naturality g)).trans (assoc _ _ _)

variable (a : L ⊣ U) [U.Faithful] [H.Additive] [PreservesFiniteColimits H]

omit [Abelian C] [Abelian D] [H.Additive] in
include a in
theorem ext_left {s t : H ⟶ J} (h : ∀ V, s.app (L.obj V) = t.app (L.obj V)) : s = t := by
  refine NatTrans.ext (funext fun X => ?_)
  apply (cancel_epi (H.map (a.counit.app X))).mp
  erw [s.naturality, t.naturality, h (U.obj X)]
  rfl

variable [J.PreservesZeroMorphisms]

private theorem descend (t : L ⋙ H ⟶ L ⋙ J) (h : Compatible a t) (X : C) :
    ∃ g : H.obj X ⟶ J.obj X, H.map (a.counit.app X) ≫ g =
      t.app (U.obj X) ≫ J.map (a.counit.app X) := by
  let f := a.counit.app X
  let k := a.counit.app (kernel f) ≫ kernel.ι f
  have z : H.map (kernel.ι f) ≫ t.app (U.obj X) ≫ J.map f = 0 := by
    apply (cancel_epi (H.map (a.counit.app (kernel f)))).mp
    erw [comp_zero, ← H.map_comp_assoc, ← assoc, (compatible_iff a t).mp h k, assoc,
      ← J.map_comp, show k ≫ f = 0 by simp [k], J.map_zero, comp_zero]
  let S := ShortComplex.mk _ _ (kernel.condition f)
  have ex : S.ShortExact := { exact := ShortComplex.exact_kernel f }
  obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' (CokernelCofork.mapIsColimit _ ex.gIsCokernel H) _ z
  exact ⟨g, hg⟩

/-- The counit square on free objects is the full extension criterion. -/
theorem extension_iff (t : L ⋙ H ⟶ L ⋙ J) :
    (∃! s : H ⟶ J, ∀ V, s.app (L.obj V) = t.app V) ↔ Compatible a t := by
  constructor
  · rintro ⟨s, hs, _⟩ V
    rw [← hs, ← hs]
    exact s.naturality _
  intro h
  choose g hg using descend a t h
  have nat {X Y} (f : X ⟶ Y) : H.map f ≫ g Y = g X ≫ J.map f := by
    apply (cancel_epi (H.map (a.counit.app X))).mp
    have e : a.counit.app X ≫ f = L.map (U.map f) ≫ a.counit.app Y :=
      (a.counit.naturality f).symm
    have m : H.map (L.map (U.map f)) ≫ t.app (U.obj Y) =
        t.app (U.obj X) ≫ J.map (L.map (U.map f)) := t.naturality (U.map f)
    erw [← H.map_comp_assoc, e, H.map_comp, assoc, hg, ← assoc, m, assoc,
      ← J.map_comp, ← e, ← assoc, hg, assoc, J.map_comp]
  have ev (V) : g (L.obj V) = t.app V := by
    apply (cancel_epi (H.map (a.counit.app (L.obj V)))).mp
    exact (hg _).trans (h V).symm
  exact ⟨⟨g, @nat⟩, ev, fun s hs => ext_left a fun V => (hs V).trans (ev V).symm⟩

section Dual

variable (b : U ⊣ L) [J.Additive] [PreservesFiniteLimits J]

omit [Abelian C] [Abelian D] [H.Additive] [J.Additive] [J.PreservesZeroMorphisms]
  [PreservesFiniteColimits H] in
include b in
theorem ext_right {s t : H ⟶ J} (h : ∀ V, s.app (L.obj V) = t.app (L.obj V)) : s = t := by
  refine NatTrans.ext (funext fun X => ?_)
  apply (cancel_mono (J.map (b.unit.app X))).mp
  erw [← s.naturality, ← t.naturality, h (U.obj X)]
  rfl

omit [PreservesFiniteColimits H] [J.PreservesZeroMorphisms] in
/-- Dual descent along a faithful left adjoint. The unit only needs
testing on cofree objects. -/
theorem coextension_iff (t : L ⋙ H ⟶ L ⋙ J) :
    (∃! s : H ⟶ J, ∀ V, s.app (L.obj V) = t.app V) ↔
      ∀ V, H.map (b.unit.app (L.obj V)) ≫ t.app (U.obj (L.obj V)) =
        t.app V ≫ J.map (b.unit.app (L.obj V)) := by
  constructor
  · rintro ⟨s, hs, _⟩ V
    rw [← hs, ← hs]
    exact s.naturality _
  intro h
  let := preservesFiniteColimits_op J
  let u : L.op ⋙ J.op ⟶ L.op ⋙ H.op := NatTrans.op t
  have hu : Compatible b.op u := fun V => congrArg Quiver.Hom.op (h V.unop).symm
  obtain ⟨s, hs, _⟩ := (extension_iff b.op u).mpr hu
  have ev (V : A) : (NatTrans.unop s).app (L.obj V) = t.app V :=
    congrArg Quiver.Hom.unop (hs (Opposite.op V))
  exact ⟨_, ev, fun r hr => ext_right b fun V => (hr V).trans (ev V).symm⟩

end Dual

end CatLib.Endomorphisms
