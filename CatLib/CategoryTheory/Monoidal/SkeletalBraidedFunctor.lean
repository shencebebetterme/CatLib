/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:59:39 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceKernel
public import CatLib.GroupTheory.SymmetricMultiplier
public import CatLib.CategoryTheory.Monoidal.SkeletalCocycleFunctor

/-! # Braided functors between skeletal abelian cocycles

For the coefficient-fixing functor on a fixed homomorphism of degrees,
the scalar of its tensorator is a cochain witnessing equality in abelian
cohomology. The trace identifies the maps admitting such a functor.
Divisible coefficients give uniqueness up to monoidal natural isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory

variable {G H A : Type*} [CommGroup G] [CommGroup H] [CommGroup A]
    (v : cocycles G A) (w : cocycles H A) (f : G →* H)

abbrev pent {I : Type*} [CommGroup I] (v : cocycles I A) := Laws.pentagon v.property

/-- A coefficient-fixing functor between the underlying groupoids. -/
abbrev labelFunctor : Model v ⥤ Model w := SkeletalCocycle.functor (pent v) (pent w) f

/-- A braided comparison encodes the full abelian boundary, including its
braiding component with the ratio j(y,x)/j(x,y). -/
theorem tensorator_boundary (m : (labelFunctor v w f).Braided) :
    v = pull f w * boundary G A (SkeletalCocycle.tensorator (pent v) (pent w) f m.toMonoidal) := by
  let j := SkeletalCocycle.tensorator (pent v) (pent w) f m.toMonoidal
  apply Subtype.ext
  apply Prod.ext
  · funext x y z
    exact SkeletalCocycle.tensorator_gauge (pent v) (pent w) f m.toMonoidal x y z
  · funext x y
    have e := congrArg CategoricalGroupModel.Hom.scalar (m.braided ⟨x⟩ ⟨y⟩)
    change j x y * v.val.2 x y = w.val.2 (f x) (f y) * j y x at e
    change v.val.2 x y = w.val.2 (f x) (f y) * (j y x / j x y)
    rwa [← mul_div_assoc, eq_div_iff_mul_eq', mul_comm (v.val.2 x y)]

/-- An abelian boundary supplies the braided comparison, including its
unit map in the unnormalized convention. -/
@[instance_reducible] def ofBoundary (j : G → G → A) (h : v = pull f w * boundary G A j) :
    (labelFunctor v w f).Braided :=
  let gauge : IsAssociatorGauge v.val.1 (fun a b c => w.val.1 (f a) (f b) (f c)) j :=
    fun a b c => congrArg (fun z : cocycles G A => z.val.1 a b c) h
  let m := SkeletalCocycle.gaugeEquiv (pent v) (pent w) f ⟨j, gauge⟩
  { m with
    braided := fun X Y => by
      apply CategoricalGroupModel.Hom.ext
      let x := X.degree
      let y := Y.degree
      change j x y * v.val.2 x y = w.val.2 (f x) (f y) * j y x
      have e := congrArg (fun z : cocycles G A => z.val.2 x y) h
      change v.val.2 x y = w.val.2 (f x) (f y) * (j y x / j x y) at e
      rwa [← mul_div_assoc, eq_div_iff_mul_eq', mul_comm (v.val.2 x y)] at e }

/-- For finite source degree group, precisely the maps preserving the
quadratic form lift to braided functors fixing the coefficients. -/
theorem braidedFunctor_iff [Finite G] : Nonempty (labelFunctor v w f).Braided ↔
    ∀ x, v.val.2 x x = w.val.2 (f x) (f x) := by
  constructor
  · rintro ⟨m⟩ x
    have e := congrArg (fun z : cocycles G A => z.val.2 x x) (tensorator_boundary v w f m)
    simpa [pull, boundary] using e
  · intro h
    obtain ⟨j,e⟩ := exists_boundary (v / pull f w) (fun x => div_eq_one.mpr (h x))
    exact ⟨ofBoundary v w f j (by rw [e, mul_comm, div_mul_cancel])⟩

/-- For divisible coefficients any two lifts of the same map on degrees
are monoidally isomorphic. This part works for arbitrary degree groups. -/
theorem braidedFunctor_unique [RootableBy A ℕ] (m n : (labelFunctor v w f).Braided) :
    Nonempty (SkeletalCocycle.MonoidalIso (pent v) (pent w) f m.toMonoidal n.toMonoidal) := by
  let e := SkeletalCocycle.gaugeEquiv (pent v) (pent w) f
  let j := e.symm m.toMonoidal
  let l := e.symm n.toMonoidal
  have eq : boundary G A j.val = boundary G A l.val := mul_left_cancel
    ((tensorator_boundary v w f m).symm.trans (tensorator_boundary v w f n))
  obtain ⟨a, h⟩ := (boundary_eq_iff _ _).mp eq
  have iso := (SkeletalCocycle.nonempty_monoidalIso_iff (pent v) (pent w) f j l).mpr
    ⟨a, fun x y => by rw [h, mul_div_assoc', mul_comm (a y) (a x), div_mul_cancel]⟩
  change Nonempty (SkeletalCocycle.MonoidalIso _ _ f (e (e.symm m.toMonoidal))
    (e (e.symm n.toMonoidal))) at iso
  simpa only [e.apply_symm_apply] using iso

end CatLib.AbelianThreeCocycle
