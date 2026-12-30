/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:42:49 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import CatLib.FusionCategory.BraidedFactors
import CatLib.TensorCategory.FaithfulOfFusion

/-! # The category of braided quotients of a fusion category

Objects are dominant linear braided tensor functors out of a fixed
category, with a monoidal adjunction. Morphisms are comparison functors
with a specified monoidal triangle, modulo compatible monoidal natural
isomorphism. Every endomorphism of a quotient is invertible. The induced
algebra functor to monoids is faithful. It is also full over an
algebraically closed field of characteristic zero.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorFunctor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- A dominant linear braided functor with a monoidal right adjoint.
`BraidedQuotient.ofFunctor` supplies the adjunction automatically. -/
structure BraidedQuotient.{s,u,v,w} (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [FusionCategory k C] [BraidedCategory C] where
  D : Type s
  [category : Category.{v} D]
  [fusion : FusionCategory k D]
  [braiding : BraidedCategory D]
  F : C ⥤ D
  [braided : F.Braided]
  [linear : F.Linear k]
  dominant : IsDominant F
  R : D ⥤ C
  [lax : R.LaxMonoidal]
  adj : F ⊣ R
  [monoidal : adj.IsMonoidal]

namespace BraidedQuotient
attribute [instance] category fusion braiding braided linear lax monoidal

universe s u v w
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [FusionCategory k C] [BraidedCategory C]

/-- The chosen adjunction supplies additivity. -/
instance additive (Q : BraidedQuotient.{s} k C) : Q.F.Additive :=
  (adjunction_additive Q.adj).1

/-- A right adjoint exists by finite representability of the exact
linear functor, without any splitting hypothesis on the field. -/
def ofFunctor {D : Type s} [Category.{v} D] [FusionCategory k D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] (dom : IsDominant F) :
    BraidedQuotient.{s} k C := by
  let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) F).2
  let := FiniteRightAdjoint.isLeftAdjoint k F
  let a := Adjunction.ofIsLeftAdjoint F
  let := a.rightAdjointLaxMonoidal
  exact { D := D, F := F, dominant := dom, R := F.rightAdjoint, adj := a }

/-- The induced algebra of a braided quotient. -/
def algebra (Q : BraidedQuotient.{s} k C) : Mon C :=
  Q.R.mapMon.obj (Mon.trivial Q.D)

/-- A monoidal comparison over the source. Additivity, linearity and
preservation of the braiding all follow from this triangle. -/
structure Triangle (Q T : BraidedQuotient.{s} k C) where
  U : Q.D ⥤ T.D
  [tensor : U.Monoidal]
  i : Q.F ⋙ U ≅ T.F
  [monoidal : i.hom.IsMonoidal]

attribute [instance] Triangle.tensor Triangle.monoidal

variable {Q T P : BraidedQuotient.{s} k C}

namespace Triangle

instance additive (t : Triangle Q T) : t.U.Additive := by
  let := Functor.additive_of_iso t.i.symm
  exact Q.dominant.additive_of_comp (IsMultifusionCategory.semisimple k)

instance linear (t : Triangle Q T) : t.U.Linear k := by
  let := Functor.linear_of_iso k t.i.symm
  exact Q.dominant.linear_of_comp k (IsMultifusionCategory.semisimple k)

instance braided (t : Triangle Q T) : t.U.Braided :=
  Q.dominant.braided_of_triangle (IsMultifusionCategory.semisimple k) t.i

/-- Every comparison of dominant quotients is dominant. -/
theorem dominant (t : Triangle Q T) : IsDominant t.U :=
  T.dominant.of_comp_iso t.i

/-- The map on induced algebras obtained by mating the triangle. -/
def algebraMap (t : Triangle Q T) : Q.algebra ⟶ T.algebra :=
  factorAlgebraMap Q.adj T.adj t.i

/-- Equality of induced maps is detected by a unique intertwiner. -/
theorem algebraMap_eq_iff (t t' : Triangle Q T) :
    t.algebraMap = t'.algebraMap ↔
      ∃! l : t.U ≅ t'.U, l.hom.IsMonoidal ∧
        Functor.whiskerLeft Q.F l.hom ≫ t'.i.hom = t.i.hom :=
  Q.dominant.factorAlgebraMap_eq_iff_unique (IsMultifusionCategory.semisimple k)
    Q.adj T.adj t.i t'.i

/-- The identity triangle. -/
def id (Q : BraidedQuotient.{s} k C) : Triangle Q Q where
  U := 𝟭 Q.D
  i := Q.F.rightUnitor

/-- The composite of two comparison triangles. -/
def comp (t : Triangle Q T) (p : Triangle T P) : Triangle Q P where
  U := t.U ⋙ p.U
  i := factorComposite t.i p.i

@[simp] theorem algebraMap_id (Q : BraidedQuotient.{s} k C) :
    (id Q).algebraMap = 𝟙 _ :=
  factorAlgebraMap_id Q.adj

@[simp] theorem algebraMap_comp (t : Triangle Q T) (p : Triangle T P) :
    (t.comp p).algebraMap = t.algebraMap ≫ p.algebraMap :=
  factorAlgebraMap_comp Q.adj T.adj P.adj t.i p.i

end Triangle

/-- Two triangles are identified by an invertible monoidal transformation
over the source. Such a transformation, if it exists, is unique. -/
instance (Q T : BraidedQuotient.{s} k C) : Setoid (Triangle Q T) where
  r t t' := ∃! l : t.U ≅ t'.U, l.hom.IsMonoidal ∧ Functor.whiskerLeft Q.F l.hom ≫ t'.i.hom = t.i.hom
  iseqv := {
    refl t := (t.algebraMap_eq_iff t).mp rfl
    symm := fun {t t'} h => (t'.algebraMap_eq_iff t).mp ((t.algebraMap_eq_iff t').mpr h).symm
    trans := fun {t t' t''} h h' => (t.algebraMap_eq_iff t'').mp
      (((t.algebraMap_eq_iff t').mpr h).trans ((t'.algebraMap_eq_iff t'').mpr h')) }

instance : Category (BraidedQuotient.{s} k C) where
  Hom Q T := Quotient (inferInstance : Setoid (Triangle Q T))
  id Q := Quotient.mk' (Triangle.id Q)
  comp := Quotient.map₂ Triangle.comp (by
    intro t t' h p p' h'
    exact (Triangle.algebraMap_eq_iff _ _).mp (by
      rw [Triangle.algebraMap_comp,Triangle.algebraMap_comp,
        (t.algebraMap_eq_iff t').mpr h,(p.algebraMap_eq_iff p').mpr h']))
  id_comp := by
    intro Q T f
    induction f using Quotient.inductionOn with
    | _ t => exact Quotient.sound ((Triangle.algebraMap_eq_iff _ _).mp (by simp))
  comp_id := by
    intro Q T f
    induction f using Quotient.inductionOn with
    | _ t => exact Quotient.sound ((Triangle.algebraMap_eq_iff _ _).mp (by simp))
  assoc := by
    intro Q T P W f g h
    induction f,g,h using Quotient.inductionOn₃ with
    | _ t p r => exact Quotient.sound ((Triangle.algebraMap_eq_iff _ _).mp (by simp))

/-- The arrow represented by a triangle. -/
def Triangle.hom (t : Triangle Q T) : Q ⟶ T := Quotient.mk' t

theorem Triangle.hom_eq_iff (t t' : Triangle Q T) :
    t.hom = t'.hom ↔ ∃! l : t.U ≅ t'.U, l.hom.IsMonoidal ∧
      Functor.whiskerLeft Q.F l.hom ≫ t'.i.hom = t.i.hom :=
  Quotient.eq

/-- A compatible isomorphism of representatives suffices to identify
the arrows. Its uniqueness follows from dominance. -/
theorem Triangle.hom_eq_of (t p : Triangle Q T) (e : t.U ≅ p.U) [m : e.hom.IsMonoidal]
    (h : ∀ X, e.hom.app (Q.F.obj X) ≫ p.i.hom.app X = t.i.hom.app X) : t.hom = p.hom := by
  refine (t.hom_eq_iff p).mpr ⟨e,⟨inferInstance,NatTrans.ext (funext h)⟩,?_⟩
  rintro j ⟨_,hj⟩
  apply Iso.ext
  apply (Q.dominant.generates (IsMultifusionCategory.semisimple k)).natTrans_ext
  intro X
  apply (cancel_mono (p.i.hom.app X)).mp
  exact (congrArg (fun a => a.app X) hj).trans (h X).symm

@[simp] theorem Triangle.comp_hom_app (t : Triangle Q T) (p : Triangle T P) (X : C) :
    (t.comp p).i.hom.app X = p.U.map (t.i.hom.app X) ≫ p.i.hom.app X := by
  change 𝟙 _ ≫ (_ ≫ _) = _
  rw [Category.id_comp]
  rfl

/-- A represented arrow is invertible exactly when its comparison
functor is an equivalence, over any field. -/
theorem Triangle.isIso_iff (t : Triangle Q T) : IsIso t.hom ↔ t.U.IsEquivalence := by
  constructor
  · intro h
    let r : Triangle T Q := Quotient.out (inv t.hom)
    have e : r.hom = inv t.hom := Quotient.out_eq _
    have a : (t.comp r).hom = (Triangle.id Q).hom :=
      show t.hom ≫ r.hom = 𝟙 Q by rw [e, IsIso.hom_inv_id]
    have b : (r.comp t).hom = (Triangle.id T).hom :=
      show r.hom ≫ t.hom = 𝟙 T by rw [e, IsIso.inv_hom_id]
    obtain ⟨η, _, _⟩ := ((t.comp r).hom_eq_iff _).mp a
    obtain ⟨ε, _, _⟩ := ((r.comp t).hom_eq_iff _).mp b
    exact (CategoryTheory.Equivalence.mk t.U r.U η.symm ε).isEquivalence_functor
  intro h
  let E := t.U.asEquivalence
  let : E.functor.Monoidal := t.tensor
  let := E.inverseMonoidal
  let : t.i.symm.hom.IsMonoidal := inferInstanceAs t.i.inv.IsMonoidal
  let j := Iso.compInverseIso (H := E) t.i.symm
  let : j.hom.IsMonoidal := compInverseIso_monoidal E t.i.symm
  let r : Triangle T Q := ⟨E.inverse, j⟩
  refine ⟨r.hom, ?_, ?_⟩
  · let : E.unitIso.symm.hom.IsMonoidal := inferInstanceAs E.unitInv.IsMonoidal
    apply Triangle.hom_eq_of (t.comp r) (Triangle.id Q) E.unitIso.symm
    intro X
    rw [Triangle.comp_hom_app]
    change E.unitInv.app _ ≫ 𝟙 _ = E.inverse.map (t.i.hom.app X) ≫ j.hom.app X
    simp [j, ← E.inverse.map_comp_assoc]
  · let : E.counitIso.hom.IsMonoidal := inferInstanceAs E.counit.IsMonoidal
    apply Triangle.hom_eq_of (r.comp t) (Triangle.id T) E.counitIso
    intro X
    rw [Triangle.comp_hom_app]
    change E.counit.app _ ≫ 𝟙 _ = E.functor.map (j.hom.app X) ≫ t.i.hom.app X
    rw [Category.comp_id, show j.hom.app X =
      E.inverse.map (t.i.inv.app X) ≫ E.unitInv.app (Q.F.obj X) by simp [j],
      E.functor.map_comp, ← E.counit_app_functor, Category.assoc]
    erw [E.counit_naturality_assoc (t.i.inv.app X), t.i.inv_hom_id_app, Category.comp_id]

/-- The induced algebra functor remembers the complete comparison triangle
up to compatible isomorphism. -/
def induced (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FusionCategory k C]
    [BraidedCategory C] : BraidedQuotient.{s} k C ⥤ Mon C where
  obj := algebra
  map := Quotient.lift Triangle.algebraMap (fun t t' => (t.algebraMap_eq_iff t').mpr)
  map_id := Triangle.algebraMap_id
  map_comp := by
    intro Q T P f g
    induction f,g using Quotient.inductionOn₂ with
    | _ t p => exact t.algebraMap_comp p

@[simp] theorem induced_map (t : Triangle Q T) :
    (induced k C).map t.hom = t.algebraMap := rfl

instance : (induced.{s} k C).Faithful where
  map_injective := by
    intro Q T f g
    induction f,g using Quotient.inductionOn₂ with
    | _ t p => exact fun h => Quotient.sound ((t.algebraMap_eq_iff p).mp h)

/-- Isomorphism of quotients records precisely the existence of a
linear braided equivalence over the source. -/
theorem nonempty_iso_iff :
    Nonempty (Q ≅ T) ↔ ∃ E : LinearBraidedEquivalence k Q.D T.D,
      MonoidallyIsomorphic (Q.F ⋙ E.equiv.functor) T.F := by
  constructor
  · rintro ⟨e⟩
    let t : Triangle Q T := Quotient.out e.hom
    have ht : t.hom = e.hom := Quotient.out_eq _
    let := t.isIso_iff.mp (by rw [ht]; infer_instance)
    exact ⟨{ equiv := t.U.asEquivalence, braided := t.braided, additive := t.additive,
             linear := t.linear }, t.i, t.monoidal⟩
  rintro ⟨E,i,h⟩
  let t : Triangle Q T := ⟨E.equiv.functor, i⟩
  let := t.isIso_iff.mpr E.equiv.isEquivalence_functor
  exact ⟨asIso t.hom⟩

/-- Every endomorphism is invertible over any field. Its comparison
functor fixes each object in the image of the original quotient. -/
theorem isIso_end (f : Q ⟶ Q) : IsIso f := by
  induction f using Quotient.inductionOn with
  | _ t =>
    let := AdmitsFusion.ofExisting k Q.D
    let := FusionCategory.simpleUnit (C := Q.D) k
    let := TensorCategory.faithful_of_isFusion k t.U (id_nonzero _)
    exact t.isIso_iff.mpr (Q.dominant.isEquivalence_of_fixed_images k
      (IsMultifusionCategory.semisimple k) fun X => ⟨t.i.app X⟩)

/-- Any comparison is invertible as soon as some comparison exists in
the opposite direction. The two comparisons can be chosen independently. -/
theorem isIso_iff_nonempty_reverse (f : Q ⟶ T) : IsIso f ↔ Nonempty (T ⟶ Q) := by
  refine ⟨fun h => ⟨inv f⟩, ?_⟩
  rintro ⟨g⟩
  let := isIso_end (f ≫ g)
  let := isIso_end (g ≫ f)
  have := mono_of_mono f g
  have : IsSplitEpi f := IsSplitEpi.mk' ⟨inv (g ≫ f) ≫ g, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  exact isIso_of_mono_of_isSplitEpi f

variable [IsAlgClosed k] [CharZero k]

instance : (induced.{s} k C).Full where
  map_surjective := by
    intro Q T f
    obtain ⟨U,bu,au,lu,i,mi,h⟩ := Q.dominant.factor_of_algebraMap Q.adj T.dominant T.adj f
    exact ⟨(show Triangle Q T from ⟨U,i⟩).hom,h⟩

end BraidedQuotient
end CatLib
