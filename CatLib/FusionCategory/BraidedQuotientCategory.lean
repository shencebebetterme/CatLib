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
algebra functor to monoids is fully faithful over any field. Quotients
with targets of unrelated object and Hom universes can be compared
directly by the same triangles. Their comparison classes correspond to
maps of induced algebras and compose by pasting.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorFunctor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- A dominant linear braided functor with a monoidal right adjoint.
`BraidedQuotient.ofFunctor` supplies the adjunction automatically. -/
structure BraidedQuotient.{s,d,u,v,w} (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [FusionCategory k C] [BraidedCategory C] where
  D : Type s
  [category : Category.{d} D]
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

universe s d u v w s₁ d₁ s₂ d₂
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [FusionCategory k C] [BraidedCategory C]

/-- The chosen adjunction supplies additivity. -/
instance additive (Q : BraidedQuotient.{s,d} k C) : Q.F.Additive :=
  (adjunction_additive Q.adj).1

/-- A right adjoint exists by finite representability of the exact
linear functor, without any splitting hypothesis on the field. -/
def ofFunctor {D : Type s} [Category.{d} D] [FusionCategory k D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] (dom : IsDominant F) :
    BraidedQuotient.{s,d} k C := by
  let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) F).2
  let := FiniteRightAdjoint.isLeftAdjoint k F
  let a := Adjunction.ofIsLeftAdjoint F
  let := a.rightAdjointLaxMonoidal
  exact { D := D, F := F, dominant := dom, R := F.rightAdjoint, adj := a }

/-- The induced algebra of a braided quotient. -/
def algebra (Q : BraidedQuotient.{s,d} k C) : Mon C :=
  Q.R.mapMon.obj (Mon.trivial Q.D)

/-- A monoidal comparison over the source. Additivity, linearity and
preservation of the braiding all follow from this triangle. -/
structure Triangle (Q : BraidedQuotient.{s,d} k C) (T : BraidedQuotient.{s₁,d₁} k C) where
  U : Q.D ⥤ T.D
  [tensor : U.Monoidal]
  i : Q.F ⋙ U ≅ T.F
  [monoidal : i.hom.IsMonoidal]

attribute [instance] Triangle.tensor Triangle.monoidal

variable {Q : BraidedQuotient.{s,d} k C} {T : BraidedQuotient.{s₁,d₁} k C}
    {P : BraidedQuotient.{s₂,d₂} k C}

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
def id (Q : BraidedQuotient.{s,d} k C) : Triangle Q Q where
  U := 𝟭 Q.D
  i := Q.F.rightUnitor

/-- The composite of two comparison triangles. -/
def comp (t : Triangle Q T) (p : Triangle T P) : Triangle Q P where
  U := t.U ⋙ p.U
  i := factorComposite t.i p.i

@[simp] theorem algebraMap_id (Q : BraidedQuotient.{s,d} k C) :
    (id Q).algebraMap = 𝟙 _ :=
  factorAlgebraMap_id Q.adj

@[simp] theorem algebraMap_comp (t : Triangle Q T) (p : Triangle T P) :
    (t.comp p).algebraMap = t.algebraMap ≫ p.algebraMap :=
  factorAlgebraMap_comp Q.adj T.adj P.adj t.i p.i

end Triangle

/-- Two triangles are identified by an invertible monoidal transformation
over the source. Such a transformation, if it exists, is unique. -/
instance (Q : BraidedQuotient.{s,d} k C) (T : BraidedQuotient.{s₁,d₁} k C) : Setoid (Triangle Q T) where
  r t t' := ∃! l : t.U ≅ t'.U, l.hom.IsMonoidal ∧ Functor.whiskerLeft Q.F l.hom ≫ t'.i.hom = t.i.hom
  iseqv := {
    refl t := (t.algebraMap_eq_iff t).mp rfl
    symm := fun {t t'} h => (t'.algebraMap_eq_iff t).mp ((t.algebraMap_eq_iff t').mpr h).symm
    trans := fun {t t' t''} h h' => (t.algebraMap_eq_iff t'').mp
      (((t.algebraMap_eq_iff t').mpr h).trans ((t'.algebraMap_eq_iff t'').mpr h')) }

/-- Comparison triangles modulo monoidal isomorphisms respecting their
marking. At a fixed pair of target universes these are precisely the Hom
sets of the quotient category. -/
abbrev Comparison (Q : BraidedQuotient.{s,d} k C) (T : BraidedQuotient.{s₁,d₁} k C) :=
  Quotient (inferInstance : Setoid (Triangle Q T))

/-- The class of a marked triangle. -/
def Triangle.comparison (t : Triangle Q T) : Comparison Q T := Quotient.mk' t

theorem Triangle.comparison_eq_iff (t p : Triangle Q T) :
    t.comparison = p.comparison ↔ ∃! l : t.U ≅ p.U, l.hom.IsMonoidal ∧
      Functor.whiskerLeft Q.F l.hom ≫ p.i.hom = t.i.hom :=
  Quotient.eq

/-- Pasting is well defined on classes, even when the three targets
live in different universes. -/
def Comparison.comp : Comparison Q T → Comparison T P → Comparison Q P :=
  Quotient.map₂ Triangle.comp (by
    intro t t' h p p' h'
    exact (Triangle.algebraMap_eq_iff _ _).mp (by
      rw [Triangle.algebraMap_comp,Triangle.algebraMap_comp,
        (t.algebraMap_eq_iff t').mpr h,(p.algebraMap_eq_iff p').mpr h']))

/-- The algebra map determines the marked comparison up to isomorphism.
Every map occurs, including in positive characteristic. -/
def homEquiv (Q : BraidedQuotient.{s,d} k C) (T : BraidedQuotient.{s₁,d₁} k C) :
    Comparison Q T ≃ (Q.algebra ⟶ T.algebra) :=
  Equiv.ofBijective (Quotient.lift Triangle.algebraMap (fun t p => (t.algebraMap_eq_iff p).mpr)) (by
    constructor
    · intro f g
      induction f,g using Quotient.inductionOn₂ with
      | _ t p => exact fun h => Quotient.sound ((t.algebraMap_eq_iff p).mp h)
    intro f
    obtain ⟨U,bu,au,lu,i,mi,h⟩ := Q.dominant.factor_of_algebraMap Q.adj T.dominant T.adj f
    exact ⟨(show Triangle Q T from ⟨U,i⟩).comparison,h⟩)

@[simp] theorem homEquiv_comparison (t : Triangle Q T) :
    homEquiv Q T t.comparison = t.algebraMap := rfl

@[simp] theorem homEquiv_comp (f : Comparison Q T) (g : Comparison T P) :
    homEquiv Q P (f.comp g) = homEquiv Q T f ≫ homEquiv T P g := by
  induction f,g using Quotient.inductionOn₂ with
  | _ t p => exact t.algebraMap_comp p

/-- Any faithful comparison induces a monomorphism already in the
ambient category. Faithfulness follows from the fusion hypotheses. -/
theorem homEquiv_mono (f : Comparison Q T) : Mono (homEquiv Q T f).hom := by
  induction f using Quotient.inductionOn with
  | _ t =>
    let := AdmitsFusion.ofExisting k Q.D
    let := FusionCategory.simpleUnit (C := T.D) k
    let := TensorCategory.faithful_of_isFusion k t.U (id_nonzero _)
    exact factorAlgebraMap_mono Q.adj T.adj t.i

/-- Invertibility of the map of induced algebras is equivalent to
equivalence of the comparison functor. -/
theorem Triangle.isEquivalence_iff (t : Triangle Q T) :
    t.U.IsEquivalence ↔ IsIso t.algebraMap :=
  Q.dominant.isEquivalence_iff_isIso_factorAlgebraMap Q.adj T.dominant T.adj t.i

/-- The existence of any comparison back suffices. The two triangles
need not be given with coherence between them. -/
theorem Triangle.isEquivalence_iff_reverse (t : Triangle Q T) :
    t.U.IsEquivalence ↔ Nonempty (Comparison T Q) := by
  constructor
  · intro h
    let := t.isEquivalence_iff.mp h
    exact ⟨(homEquiv T Q).symm (inv t.algebraMap)⟩
  rintro ⟨f⟩
  let p : Triangle T Q := Quotient.out f
  exact Q.dominant.isEquivalence_of_return k t.dominant (t.comp p).i

@[simp] theorem Triangle.comp_hom_app (t : Triangle Q T) (p : Triangle T P) (X : C) :
    (t.comp p).i.hom.app X = p.U.map (t.i.hom.app X) ≫ p.i.hom.app X := by
  change 𝟙 _ ≫ (_ ≫ _) = _
  rw [Category.id_comp]
  rfl

instance : Category (BraidedQuotient.{s,d} k C) where
  Hom := Comparison
  id Q := (Triangle.id Q).comparison
  comp := Comparison.comp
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

variable {Q T P : BraidedQuotient.{s,d} k C}

/-- The arrow represented by a triangle at fixed target universes. -/
def Triangle.hom (t : Triangle Q T) : Q ⟶ T := t.comparison

theorem Triangle.hom_eq_iff (t t' : Triangle Q T) :
    t.hom = t'.hom ↔ ∃! l : t.U ≅ t'.U, l.hom.IsMonoidal ∧
      Functor.whiskerLeft Q.F l.hom ≫ t'.i.hom = t.i.hom :=
  t.comparison_eq_iff t'

/-- A compatible isomorphism of representatives suffices to identify
the arrows. Its uniqueness follows from dominance. -/
theorem Triangle.hom_eq_of (t p : Triangle Q T) (e : t.U ≅ p.U) [m : e.hom.IsMonoidal]
    (h : ∀ X, e.hom.app (Q.F.obj X) ≫ p.i.hom.app X = t.i.hom.app X) : t.hom = p.hom :=
  (homEquiv Q T).injective (factorAlgebraMap_eq_of Q.adj T.adj t.i p.i e.hom (h _))

/-- The induced algebra functor remembers the complete comparison triangle
up to compatible isomorphism. -/
def induced (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FusionCategory k C]
    [BraidedCategory C] : BraidedQuotient.{s,d} k C ⥤ Mon C where
  obj := algebra
  map := fun {Q T} => homEquiv Q T
  map_id Q := Triangle.algebraMap_id Q
  map_comp := by
    intro Q T P f g
    induction f,g using Quotient.inductionOn₂ with
    | _ t p => exact t.algebraMap_comp p

@[simp] theorem induced_map (t : Triangle Q T) :
    (induced k C).map t.hom = t.algebraMap := rfl

instance : (induced.{s,d} k C).Faithful where
  map_injective {Q T} := (homEquiv Q T).injective

instance : (induced.{s,d} k C).Full where
  map_surjective {Q T} := (homEquiv Q T).surjective

/-- Every comparison arrow is monic, even when the induced algebras
are not separable. -/
instance (f : Q ⟶ T) : Mono f := by
  let H := induced k C ⋙ Mon.forget C
  have : Mono (H.map f) := homEquiv_mono (Q := Q) (T := T) f
  exact H.mono_of_mono_map this

/-- A represented arrow is invertible exactly when its comparison
functor is an equivalence, over any field. -/
theorem Triangle.isIso_iff (t : Triangle Q T) : IsIso t.hom ↔ t.U.IsEquivalence :=
  (isIso_iff_of_reflects_iso t.hom (induced k C)).symm.trans t.isEquivalence_iff.symm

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

/-- Any comparison is invertible as soon as some comparison exists in
the opposite direction. The two comparisons can be chosen independently. -/
theorem isIso_iff_nonempty_reverse (f : Q ⟶ T) : IsIso f ↔ Nonempty (T ⟶ Q) := by
  induction f using Quotient.inductionOn with
  | _ t => exact t.isIso_iff.trans t.isEquivalence_iff_reverse

/-- Every endomorphism of a quotient is invertible over any field. -/
theorem isIso_end (f : Q ⟶ Q) : IsIso f :=
  (isIso_iff_nonempty_reverse f).mpr ⟨𝟙 Q⟩

end BraidedQuotient
end CatLib
