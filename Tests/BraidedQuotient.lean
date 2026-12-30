/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:03:34 +08:00
-/
import CatLib.FusionCategory.BraidedQuotientFibers

/-! # Applications of comparison and weak terminality for braided quotients -/

open CategoryTheory CategoryTheory.Limits CatLib CatLib.TensorFunctor
noncomputable section

universe s d u v w y z p q

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [FusionCategory k C] [BraidedCategory C]

/- Over an arbitrary field, a comparison in each direction already
forces a linear braided equivalence over the source. -/
example (P Q : BraidedQuotient.{s,d} k C) (f : P ⟶ Q) (g : Q ⟶ P) :
    ∃ E : LinearBraidedEquivalence k P.D Q.D,
      MonoidallyIsomorphic (P.F ⋙ E.equiv.functor) Q.F := by
  let := (BraidedQuotient.isIso_iff_nonempty_reverse f).mpr ⟨g⟩
  exact BraidedQuotient.nonempty_iso_iff.mp ⟨asIso f⟩

example (P : BraidedQuotient.{s,d} k C) : Nonempty ((P ⟶ P) ≃ Aut P) :=
  ⟨P.endEquivAut⟩

/- Towers and the extension fibers also work over arbitrary fields. -/
example (T : BraidedQuotient.{s,d} k C) :
    Nonempty (BraidedQuotient.{s,d} k T.D ≌ Under T) :=
  ⟨T.underEquivalence⟩

example (P Q T : BraidedQuotient.{s,d} k C) (t : P.Triangle Q) (r : P.Triangle T) :
    Nonempty ({u : Q ⟶ T // t.hom ≫ u = r.hom} ≃ (t.tail ⟶ r.tail)) :=
  ⟨t.fiberEquiv r⟩

section Prescribed
variable (P : BraidedQuotient.{s,d} k C) (Q : BraidedQuotient.{y,z} k C)
  (R : BraidedQuotient.{p,q} k C)

/- A monoidal triangle recovers the enriched and braided structures. -/
example (U : P.D ⥤ Q.D) [U.Monoidal] (i : P.F ⋙ U ≅ Q.F) [i.hom.IsMonoidal] :
    U.Additive ∧ U.Linear k ∧ Nonempty U.Braided := by
  let t : P.Triangle Q := ⟨U,i⟩
  exact ⟨t.additive, t.linear, ⟨t.braided⟩⟩

/- Any prescribed algebra isomorphism lifts to an equivalence carrying
that same map, even when distinct algebra isomorphisms are available. -/
example (f : P.algebra ≅ Q.algebra) :
    ∃ (E : LinearBraidedEquivalence k P.D Q.D) (i : P.F ⋙ E.equiv.functor ≅ Q.F)
      (_ : i.hom.IsMonoidal), factorAlgebraMap P.adj Q.adj i = f.hom :=
  P.dominant.equivalence_of_induced_iso P.adj Q.dominant Q.adj f

/- Realizing a composite algebra map directly or by two successive
triangles gives a unique isomorphism preserving the comparison. -/
example (t : P.Triangle Q) (p : Q.Triangle R) (r : P.Triangle R)
    (h : r.algebraMap = t.algebraMap ≫ p.algebraMap) :
    ∃! l : r.U ≅ t.U ⋙ p.U, l.hom.IsMonoidal ∧
      Functor.whiskerLeft P.F l.hom ≫ (factorComposite t.i p.i).hom = r.i.hom :=
  (r.algebraMap_eq_iff (t.comp p)).mp (h.trans (t.algebraMap_comp p).symm)

/- The quotient of marked triangles has a single composition law for
all three object and Hom universes. -/
example (f : P.Comparison Q) (g : Q.Comparison R) :
    P.homEquiv R (f.comp g) = P.homEquiv Q f ≫ Q.homEquiv R g :=
  BraidedQuotient.homEquiv_comp f g

example (f : P.Comparison Q) : Mono (P.homEquiv Q f).hom :=
  BraidedQuotient.homEquiv_mono f

/- No existence theorem for a weakly terminal quotient is used here.
The isomorphism on the composite need not be monoidal. -/
example (h : IsWeaklyTerminalBraidedQuotient k P.F) (h' : IsWeaklyTerminalBraidedQuotient k Q.F)
    {U : P.D ⥤ Q.D} [U.Monoidal] (i : P.F ⋙ U ≅ Q.F) : U.IsEquivalence :=
  h.isEquivalence_of_triangle h' i

example (h : IsWeaklyTerminalBraidedQuotient k P.F) (h' : IsWeaklyTerminalBraidedQuotient k Q.F) :
    ∃ E : LinearBraidedEquivalence k P.D Q.D, MonoidallyIsomorphic (P.F ⋙ E.equiv.functor) Q.F :=
  h.comparison h'

end Prescribed

variable [IsAlgClosed k]

/- The induced character formula needs neither dominance nor linearity,
even for a disconnected algebra and an unrelated target universe. -/
example {D : Type y} [Category.{z} D] [FusionCategory k D] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R)
    [a.IsMonoidal] {A : Mon C} (et : IsEtaleAlgebraObject A.X) (tr : tensorKernel F A.X) :
    (Nat.card (A ⟶ R.mapMon.obj (Mon.trivial D)) : ℝ) = fusionFPDim k A.X :=
  (card_hom_induced_eq_iff a et).mpr tr

variable [CharZero k]

section Unbundled
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {D : Type y} [Category.{z} D] [FusionCategory k D] [BraidedCategory D]
  {B : Type*} [Category* B] [FusionCategory k B] [BraidedCategory B]
  {Q : C ⥤ D} [Q.Braided] [Q.Additive] [Q.Linear k]
  {F : C ⥤ B} [F.Braided] [F.Additive] [F.Linear k]

/- The two targets may have different object and Hom universes. -/
example (h : IsWeaklyTerminalBraidedQuotient k Q) (d : IsDominant F)
    (tr : ∀ (A : C) [MonObj A], IsEtaleAlgebraObject A →
      (∀ X, Centralizes X A) → tensorKernel F A) :
    ∃ E : LinearBraidedEquivalence k D B, MonoidallyIsomorphic (Q ⋙ E.equiv.functor) F :=
  h.comparison (d.weaklyTerminal_iff_etale.mpr tr)

/- No anisotropy hypothesis on the target outside its Müger center. -/
example (d : IsDominant Q)
    (an : letI := BraidedFusionCategory.ofExisting k D
          letI := SimpleClass.fintype k D
          IsCompletelyAnisotropic k (⊤ : ClosedSimpleClasses k D).centralizer.Category)
    {U : D ⥤ B} [U.Braided] [U.Additive] [U.Linear k] (e : Q ⋙ U ≅ F) (d' : IsDominant F) :
    U.IsEquivalence :=
  (d.weaklyTerminal_iff_mugerCenter.mpr an).isEquivalence (d'.of_comp_iso e)

end Unbundled

section Counting
variable (P Q R : BraidedQuotient.{s,d} k C)

example (h : IsWeaklyTerminalBraidedQuotient k R.F) (f : P ⟶ Q) (g : P ⟶ R) :
    (Nat.card {u : Q ⟶ R // f ≫ u = g} : ℝ) =
      fusionGlobalFPDim (C := P.D) k / fusionGlobalFPDim (C := Q.D) k :=
  BraidedQuotient.card_fiber h f g

/- Weak terminality does not impose uniqueness of endomorphisms. -/
example (h : IsWeaklyTerminalBraidedQuotient k Q.F)
    (lt : fusionGlobalFPDim (C := Q.D) k < fusionGlobalFPDim (C := C) k) :
    ¬ Subsingleton (Q ⟶ Q) := by
  intro sub
  have eq := Q.card_hom h
  have one : Nat.card (Q ⟶ Q) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨sub,⟨𝟙 Q⟩⟩
  rw [one,Nat.cast_one] at eq
  exact lt.ne ((div_eq_one_iff_eq (zero_lt_one.trans_le
    (one_le_fusionGlobalFPDim k Q.D)).ne').mp eq.symm).symm

end Counting

example [Small.{d} k] :
    Nonempty (BraidedQuotient.{s,d} k C ≌ (transparentAlgebras k C).FullSubcategory) :=
  ⟨BraidedQuotient.transparentEquivalence k C⟩

section Injectives
variable (Q P : BraidedQuotient.{s,d} k C)

example [Injective Q] (f g : P ⟶ Q) :
    ∃ e : Aut Q, f ≫ e.asIso.hom = g :=
  BraidedQuotient.exists_post_automorphism (Q.injective_iff.mp inferInstance) f g

example [Injective P] (f g : P ⟶ Q) :
    ∃! e : Aut Q, f ≫ e.asIso.hom = g :=
  P.unique_post_automorphism (P.injective_iff.mp inferInstance) f g

example (h : Maximal CondensableAlgebraClass.Transparent
    (CondensableAlgebraClass.of (induced_condensable (k := k) Q.adj))) :
    IsCoseparator Q :=
  Q.coseparator_iff.mpr ((Q.dominant.weaklyTerminal_iff_maximal_induced Q.adj).mpr h)

example : EnoughInjectives (BraidedQuotient.{s,d} k C) := inferInstance
example : Balanced (BraidedQuotient.{s,d} k C) := inferInstance

end Injectives
