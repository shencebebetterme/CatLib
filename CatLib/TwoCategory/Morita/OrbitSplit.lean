/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:29:32 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Regular
public import CatLib.TwoCategory.Modules.Semisimple
public import CatLib.TwoCategory.Condensation.Separable
public import CatLib.CategoryTheory.Abelian.Subquotients

/-! # Splitting the counit of an orbit functor

Over a multifusion category in characteristic zero, every dominant
module functor between finite semisimple module categories has a right
adjoint with a module-natural section of the counit. In particular,
when the action on a single object reaches every object, the orbit
functor has a separable adjunction.

See Décoppet, *Rigid and Separable Algebras in Fusion 2-Categories*,
Definition 2.1.7 for the splitting condition on multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.ModCat
open CategoryTheory Limits
universe v u w t

section
variable {A D : Type*} [Category* A] [Category* D] [Abelian D]
  {F : A ⥤ D} {G : D ⥤ A}

/-- In a semisimple category a quotient of a subobject is a quotient
of the ambient object. Thus every target of a dominant `F` is a quotient
of some `F.obj x`. -/
theorem epiImage_of_dominant (ss : ∀ y : D, IsFiniteSemisimple y)
    (dom : IsDominant F) (y : D) : ∃ (x : A) (b : F.obj x ⟶ y), Epi b := by
  obtain ⟨x, s, i, p, hi, hp⟩ := dom y
  let (z : D) : Projective z := projective_of_semisimple ss z
  have ex := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i)
    hi (inferInstanceAs (Epi (cokernel.π i)))
  let sp := ex.splittingOfProjective
  let r : F.obj x ⟶ s := sp.r
  have h : i ≫ r = 𝟙 s := sp.f_r
  exact ⟨x, r ≫ p, epi_of_epi_fac (show i ≫ r ≫ p = p by
    rw [← Category.assoc, h, Category.id_comp])⟩

/-- A dominant left adjoint to a semisimple target has pointwise epic
counit. An epimorphism `F.obj x ⟶ y` factors through the counit by adjunction. -/
theorem epiCounitApp (ss : ∀ y : D, IsFiniteSemisimple y) (dom : IsDominant F)
    (a : F ⊣ G) (y : D) : Epi (a.counit.app y) := by
  obtain ⟨x,b,hb⟩ := epiImage_of_dominant ss dom y
  exact epi_of_epi_fac ((a.homEquiv x y).symm_apply_apply b)

end

variable {k : Type w} [Field k] {E : Type t} [Category.{v} E]
  [MultifusionCategory k E] {M N : ModCat.{v,u} k E}

/-- The counit of a dominant module functor is epic in the category
of module functors. Equality of 2-cells is detected on components. -/
theorem epiCounitOfDominant {f : M ⟶ N} {g : N ⟶ M}
    (d : RightExactModuleFunctor.AdjunctionData f g)
    (h : IsDominant f.obj.toFunctor) :
    Epi (adjunction (F := f) (G := g) d).counit where
  left_cancellation η θ eq := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext y
    let := epiCounitApp N.semisimple h d.adj y
    exact (cancel_epi (d.adj.counit.app y)).mp congr($(eq).hom.hom.app y)

variable [IsAlgClosed k] [CharZero k]

/-- Choose the mate-defined right adjoint of `f` and split its counit
in the semisimple category of module endofunctors. The section respects
the action because the entire factorization takes place in `N ⟶ N`. -/
def separableOfDominant (f : M ⟶ N) (h : IsDominant f.obj.toFunctor) :
    SeparableAdjunction f (rightAdjointData f).1 := by
  let d := RightExactModuleFunctor.rightAdjointData f N.exactAction
  let a := (rightAdjointData f).2
  letI : Epi a.counit := epiCounitOfDominant (f := f) (g := d.1) d.2 h
  letI := projective_of_semisimple
    (fun g : N ⟶ N => LocallyFiniteSemisimple.semisimple (k := k) g) (𝟙 N)
  exact ⟨a, Projective.factorThru (𝟙 _) a.counit, Projective.factorThru_comp _ _⟩

/-- An essentially surjective module functor has a separable adjunction. -/
def separableOfEssSurj (f : M ⟶ N) (h : f.obj.toFunctor.EssSurj) :
    SeparableAdjunction f (rightAdjointData f).1 := by
  apply separableOfDominant f
  intro y
  let e := f.obj.toFunctor.objObjPreimageIso y
  exact ⟨f.obj.toFunctor.objPreimage y, y, e.inv, 𝟙 y, inferInstance, inferInstance⟩

/-- If the orbit `X ↦ X ⊙ₗ m` is essentially surjective, the regular
module condenses onto `P` with this prescribed projection. -/
def orbitSeparable {E : Type u} [Category.{v} E] [MultifusionCategory k E]
    (P : ModCat.{v,u} k E) (m : P)
    (h : ((regularHom P).inverse.obj m).obj.toFunctor.EssSurj) :
    SeparableAdjunction ((regularHom P).inverse.obj m)
      (rightAdjointData ((regularHom P).inverse.obj m)).1 :=
  separableOfEssSurj _ h

section Orbit
open MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
variable {E : Type u} [Category.{v} E] [MultifusionCategory k E]
  (P : ModCat.{v,u} k E) (m : P)

/-- The orbit 1-cell with underlying functor definitionally
`MonoidalLeftAction.actionRight E m`. -/
def orbitMap : regular k E ⟶ P :=
  ⟨actionRightModuleFunctor (C := E) m, LinearModuleCategory.rightExact_right (C := E) (k := k) m,
    LinearModuleCategory.linear_right (C := E) (k := k) m⟩

omit [IsAlgClosed k] [CharZero k] in
theorem orbitMap_functor : (orbitMap P m).obj.toFunctor = actionRight E m := rfl

/-- The explicit orbit agrees with the inverse of the regular hom
equivalence. The comparison at the tensor unit is given by `λₗ m`. -/
def orbitMapIso : orbitMap P m ≅ (regularHom P).inverse.obj m :=
  (regularHom P).unitIso.app (orbitMap P m) ≪≫
    (regularHom P).inverse.mapIso (λₗ[E] m)

/-- Direct version requiring essential surjectivity of the action itself. -/
def actionSeparable (h : (actionRight E m).EssSurj) :
    SeparableAdjunction (orbitMap P m) (rightAdjointData (orbitMap P m)).1 :=
  separableOfEssSurj _ h

end Orbit

end CatLib.TwoCategory.ModCat
