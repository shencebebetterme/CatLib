/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:42:49 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.RightAdjoint
public import CatLib.FusionCategory.BraidedFactors

/-! # The category of braided quotients of a fusion category

Objects are dominant linear braided tensor functors out of a fixed
category, with a monoidal adjunction. Morphisms are comparison functors
with a specified monoidal triangle, modulo compatible monoidal natural
isomorphism. The induced algebra functor to monoids is fully faithful.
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
  [additive : F.Additive]
  [linear : F.Linear k]
  dominant : IsDominant F
  R : D ⥤ C
  [lax : R.LaxMonoidal]
  adj : F ⊣ R
  [monoidal : adj.IsMonoidal]

namespace BraidedQuotient
attribute [instance] category fusion braiding braided additive linear lax monoidal

universe s u v w
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [FusionCategory k C] [BraidedCategory C]

/-- In the common hom universe the right adjoint can always be chosen. -/
def ofFunctor [IsAlgClosed k] {D : Type s} [Category.{v} D] [FusionCategory k D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] (dom : IsDominant F) :
    BraidedQuotient.{s} k C := by
  let := SimpleClass.fintype k C
  let h := SemisimpleAdjoint.exists_rightAdjoint k F
  let a := Classical.choice h.choose_spec
  let := a.rightAdjointLaxMonoidal
  exact { D := D, F := F, dominant := dom, R := h.choose, adj := a }

/-- The induced algebra of a braided quotient. -/
def algebra (Q : BraidedQuotient.{s} k C) : Mon C :=
  Q.R.mapMon.obj (Mon.trivial Q.D)

/-- A comparison of two quotients, including the isomorphism over the source. -/
structure Triangle (Q T : BraidedQuotient.{s} k C) where
  U : Q.D ⥤ T.D
  [braided : U.Braided]
  [additive : U.Additive]
  [linear : U.Linear k]
  i : Q.F ⋙ U ≅ T.F
  [monoidal : i.hom.IsMonoidal]

attribute [instance] Triangle.braided Triangle.additive Triangle.linear Triangle.monoidal

variable {Q T P : BraidedQuotient.{s} k C}

namespace Triangle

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

variable [IsAlgClosed k] [CharZero k]

instance : (induced.{s} k C).Full where
  map_surjective := by
    intro Q T f
    obtain ⟨U,bu,au,lu,i,mi,h⟩ := Q.dominant.factor_of_algebraMap Q.adj T.dominant T.adj f
    exact ⟨(show Triangle Q T from ⟨U,i⟩).hom,h⟩

/-- A represented arrow is invertible exactly when its comparison
functor is an equivalence. -/
theorem Triangle.isIso_iff (t : Triangle Q T) : IsIso t.hom ↔ t.U.IsEquivalence := by
  rw [← isIso_iff_of_reflects_iso t.hom (induced k C),induced_map]
  exact (Q.dominant.isEquivalence_iff_isIso_factorAlgebraMap Q.adj T.dominant T.adj t.i).symm

/-- Every endomorphism is invertible, although different compatible
self-comparisons may define distinct automorphisms. -/
theorem isIso_end (f : Q ⟶ Q) : IsIso f := by
  induction f using Quotient.inductionOn with
  | _ t =>
    exact t.isIso_iff.mpr ((isEquivalence_iff_globalFPDim_of_dominant k t.U t.dominant).mpr rfl)

/-- The functor on induced algebras preserves and detects the existence
of a linear braided equivalence over the source. -/
theorem nonempty_iso_iff :
    Nonempty (Q ≅ T) ↔ ∃ E : LinearBraidedEquivalence k Q.D T.D,
      MonoidallyIsomorphic (Q.F ⋙ E.equiv.functor) T.F := by
  rw [Q.dominant.equivalence_iff_induced_iso (k := k) (P := T.D) (T := T.F) (S := T.R)
    Q.adj T.dominant T.adj]
  exact ⟨fun ⟨e⟩ => ⟨(induced k C).mapIso e⟩,fun ⟨e⟩ => ⟨(induced k C).preimageIso e⟩⟩

end BraidedQuotient
end CatLib
