/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:05:20 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DominantComposite
public import CatLib.FusionCategory.DominantRestriction
public import CatLib.FusionCategory.DominantTriangle
public import CatLib.FusionCategory.BraidedHomResize

/-! # Weakly terminal braided quotients

A dominant linear braided tensor functor is weakly terminal when it
factors through every other such functor with the same source.
Testing targets in the universes of a de-equivariantization suffices.
Independent resizing of objects and morphisms makes this equivalent to
testing all sizes over any field. The existence proof uses a Tannakian
quotient over an algebraically closed field of characteristic zero.
-/

@[expose] public section
namespace CatLib
open CategoryTheory EquivariantObject
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

universe u v w z y s t

/-- Weak terminality in the category of braided quotients up to
monoidal isomorphism. Only targets of the size of a de-equivariantization
are tested here. See `IsWeaklyTerminalBraidedQuotient.factor` for
factorization through a quotient of any size. -/
structure IsWeaklyTerminalBraidedQuotient (k : Type w) [Field k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [BraidedCategory C]
    {D : Type z} [Category.{y} D] [FusionCategory k D] [BraidedCategory D]
    (Q : C ⥤ D) [Q.Braided] [Q.Additive] [Q.Linear k] : Prop where
  dominant : IsDominant Q
  factor_small : ∀ {B : Type (max u v)} [Category.{v} B] [FusionCategory k B] [BraidedCategory B]
      (F : C ⥤ B) [F.Braided] [F.Additive] [F.Linear k], IsDominant F →
    ∃ (T : B ⥤ D) (_ : T.Braided) (_ : T.Additive) (_ : T.Linear k),
      MonoidallyIsomorphic (F ⋙ T) Q

variable {k : Type w} [Field k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [BraidedCategory C]
    {D : Type z} [Category.{y} D] [FusionCategory k D] [BraidedCategory D]
    {B : Type s} [Category.{t} B] [FusionCategory k B] [BraidedCategory B]
    {Q : C ⥤ D} [Q.Braided] [Q.Additive] [Q.Linear k]
    {F : C ⥤ B} [F.Braided] [F.Additive] [F.Linear k]

/-- A restriction presentation trivializing every transparent étale
algebra gives a weakly terminal quotient after forgetting the action. -/
theorem LinearBraidedEquivalence.weaklyTerminal_forget [IsAlgClosed k] [CharZero k]
    {G : Type w} [Group G] [Fintype G] [CategoricalGroupAction G B]
    [TensorGroupAction k G B] [IsBraidedGroupAction G B]
    (E : LinearBraidedEquivalence k C (EquivariantObject G B))
    (ker : ∀ (A : C) [MonObj A], IsEtaleAlgebraObject A → (∀ X, Centralizes X A) →
      IsSumOfTensorUnits (E.equiv.functor.obj A).obj) :
    IsWeaklyTerminalBraidedQuotient k (E.equiv.functor ⋙ forget G B) := by
  refine ⟨dominant_forget E.equiv,?_⟩
  intro P p f b R br ad lin dr
  obtain ⟨T,bt,at',lt',_,cmp,_⟩ := dr.factor_forget E ker
  exact ⟨T,bt,at',lt',cmp⟩

/-- Every braided fusion category has a weakly terminal quotient. -/
theorem IsWeaklyTerminalBraidedQuotient.exists (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [FusionCategory k C] [BraidedCategory C] :
    ∃ (B : Type (max u v)) (_ : Category.{v} B) (_ : BraidedFusionCategory k B)
      (Q : C ⥤ B) (_ : Q.Braided) (_ : Q.Additive) (_ : Q.Linear k),
      IsWeaklyTerminalBraidedQuotient k Q := by
  let := BraidedFusionCategory.ofExisting k C
  obtain ⟨G,g,fin,B,cat,fus,act,ten,br,E,_,ker⟩ :=
    Deequivariantization.etale_quotient k C
  exact ⟨B,cat,fus,_,_,_,_,E.weaklyTerminal_forget ker⟩

namespace IsWeaklyTerminalBraidedQuotient

/-- A factor can be chosen through a quotient of arbitrary size.
Dominance of the factor is automatic. -/
theorem factor (h : IsWeaklyTerminalBraidedQuotient k Q) (d : IsDominant F) :
    ∃ (T : B ⥤ D) (_ : T.Braided) (_ : T.Additive) (_ : T.Linear k),
      IsDominant T ∧ MonoidallyIsomorphic (F ⋙ T) Q := by
  let := TensorCategory.small_field k C
  obtain ⟨P,cat,fus,⟨E⟩⟩ := BraidedFusionCategory.exists_model_of_small_field.{max u v,v} k B
  let G := E.symm.equiv.functor
  have du := d.comp_equivalence_iso (Iso.refl (F ⋙ G))
  obtain ⟨R,_,_,_,m⟩ := h.factor_small (F ⋙ G) du
  have cmp := (MonoidallyIsomorphic.assoc F G R).symm.trans m
  exact ⟨G ⋙ R,inferInstance,inferInstance,inferInstance,h.dominant.of_comp_iso cmp.choose,cmp⟩

/-- The target has least global Frobenius–Perron dimension. -/
theorem dimension_le [IsAlgClosed k] (h : IsWeaklyTerminalBraidedQuotient k Q) (d : IsDominant F) :
    fusionGlobalFPDim (C := D) k ≤ fusionGlobalFPDim (C := B) k := by
  obtain ⟨T,_,_,_,dt,_⟩ := h.factor d
  exact globalFPDim_le_of_dominant k T dt

/-- Every further dominant braided functor from the target is an
equivalence. -/
theorem isEquivalence (h : IsWeaklyTerminalBraidedQuotient k Q)
    {T : D ⥤ B} [T.Braided] [T.Additive] [T.Linear k] (d : IsDominant T) : T.IsEquivalence := by
  obtain ⟨pl,pc⟩ := Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) T
  obtain ⟨U,_,_,_,_,i⟩ := h.factor (h.dominant.comp d)
  exact h.dominant.isEquivalence_of_return k d ((Functor.associator Q T U).symm ≪≫ i.choose)

/-- In a triangle over the source between weakly terminal quotients,
any tensor comparison functor is an equivalence. The natural isomorphism
need not respect tensor products. -/
theorem isEquivalence_of_triangle (h : IsWeaklyTerminalBraidedQuotient k Q)
    (h' : IsWeaklyTerminalBraidedQuotient k F) {T : D ⥤ B}
    [T.Monoidal] (i : Q ⋙ T ≅ F) : T.IsEquivalence := by
  obtain ⟨U,_,_,_,_,j⟩ := h.factor h'.dominant
  exact h.dominant.isEquivalence_of_return k (h'.dominant.of_comp_iso i)
    ((Functor.associator Q T U).symm ≪≫ Functor.isoWhiskerRight i U ≪≫ j.choose)

/-- A linear braided equivalence comparing the two targets over the
source. Automorphisms of either triangle are allowed. -/
theorem comparison (h : IsWeaklyTerminalBraidedQuotient k Q)
    (h' : IsWeaklyTerminalBraidedQuotient k F) :
    ∃ E : LinearBraidedEquivalence k D B, MonoidallyIsomorphic (Q ⋙ E.equiv.functor) F := by
  obtain ⟨T,bt,at',lt',dt,i⟩ := h'.factor h.dominant
  let := h.isEquivalence dt
  exact ⟨{ equiv := T.asEquivalence, braided := bt, additive := at', linear := lt' },i⟩

/-- Move weak terminality across a monoidal comparison over the source. -/
theorem of_comparison (h : IsWeaklyTerminalBraidedQuotient k F)
    (E : LinearBraidedEquivalence k D B)
    (i : MonoidallyIsomorphic (Q ⋙ E.equiv.functor) F) :
    IsWeaklyTerminalBraidedQuotient k Q := by
  let := E.equiv.inverseMonoidal
  have d : IsDominant Q := (IsDominant.postcomp_iff_iso i.choose).mp h.dominant
  refine ⟨d,?_⟩
  intro P cat fus br G bg ag lg dg
  obtain ⟨S,_,_,_,cmp⟩ := h.factor_small G dg
  obtain ⟨u,mu⟩ := cmp.trans i.symm
  have r : MonoidallyIsomorphic ((G ⋙ S) ⋙ E.equiv.inverse) Q :=
    ⟨_,compInverseIso_monoidal E.equiv u⟩
  exact ⟨S ⋙ E.symm.equiv.functor,inferInstance,inferInstance,inferInstance,
    (MonoidallyIsomorphic.assoc G S E.equiv.inverse).symm.trans r⟩

variable [IsAlgClosed k]

/-- Once one weakly terminal quotient is known, a single global
dimension comparison detects every other one. -/
theorem iff_dimension_eq (h : IsWeaklyTerminalBraidedQuotient k F) (d : IsDominant Q) :
    IsWeaklyTerminalBraidedQuotient k Q ↔
      fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := B) k := by
  refine ⟨fun w => (w.dimension_le h.dominant).antisymm (h.dimension_le d), ?_⟩
  intro eq
  obtain ⟨T,bt,at',lt',dt,i⟩ := h.factor d
  let := (isEquivalence_iff_globalFPDim_of_dominant k T dt).mpr eq
  exact h.of_comparison { equiv := T.asEquivalence, braided := bt, additive := at', linear := lt' } i

/-- The index of a weakly terminal quotient bounds the index of every
other quotient, including quotients in larger universes. -/
theorem index_le (h : IsWeaklyTerminalBraidedQuotient k Q) (d : IsDominant F) :
    fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := B) k ≤
      fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k :=
  (div_le_div_iff_of_pos_left
    (lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k C))
    (lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k B))
    (lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k D))).mpr (h.dimension_le d)

end IsWeaklyTerminalBraidedQuotient

namespace IsDominant

variable [IsAlgClosed k] [CharZero k]

/-- Weak terminality is intrinsic to the target. -/
theorem weaklyTerminal_iff_identity (d : IsDominant Q) :
    IsWeaklyTerminalBraidedQuotient k Q ↔ IsWeaklyTerminalBraidedQuotient k (𝟭 D) := by
  constructor
  · intro h
    obtain ⟨P,cat,fus,U,_,_,_,w⟩ := IsWeaklyTerminalBraidedQuotient.exists k D
    apply (w.iff_dimension_eq (of_essSurj (𝟭 D))).mpr
    exact (isEquivalence_iff_globalFPDim_of_dominant k U w.dominant).mp
      (h.isEquivalence w.dominant)
  · intro h
    obtain ⟨P,cat,fus,U,_,_,_,w⟩ := IsWeaklyTerminalBraidedQuotient.exists k C
    obtain ⟨T,_,_,_,dt,_⟩ := w.factor d
    exact (w.iff_dimension_eq d).mpr
      ((isEquivalence_iff_globalFPDim_of_dominant k T dt).mp (h.isEquivalence dt))

/-- It suffices to test further dominant functors with targets of the
size of a de-equivariantization of the current target. -/
theorem weaklyTerminal_iff_isEquivalence (d : IsDominant Q) :
    IsWeaklyTerminalBraidedQuotient k Q ↔
      ∀ {P : Type (max z y)} [Category.{y} P] [FusionCategory k P] [BraidedCategory P]
        (T : D ⥤ P) [T.Braided] [T.Additive] [T.Linear k], IsDominant T → T.IsEquivalence := by
  refine ⟨fun h _ _ _ _ _ _ _ _ dt => h.isEquivalence dt, ?_⟩
  intro h
  obtain ⟨P,cat,fus,U,_,_,_,w⟩ := IsWeaklyTerminalBraidedQuotient.exists k D
  apply d.weaklyTerminal_iff_identity.mpr
  exact (w.iff_dimension_eq (of_essSurj (𝟭 D))).mpr
    ((isEquivalence_iff_globalFPDim_of_dominant k U w.dominant).mp (h U w.dominant))

/-- A dominant linear braided tensor functor is weakly terminal if and
only if it attains the greatest index. -/
theorem weaklyTerminal_iff_greatest_index (d : IsDominant Q) :
    IsWeaklyTerminalBraidedQuotient k Q ↔
      ∀ {P : Type (max u v)} [Category.{v} P] [FusionCategory k P] [BraidedCategory P]
        (T : C ⥤ P) [T.Braided] [T.Additive] [T.Linear k], IsDominant T →
        fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := P) k ≤
          fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k := by
  refine ⟨fun h _ _ _ _ _ _ _ _ dt => h.index_le dt, ?_⟩
  intro h
  obtain ⟨P,cat,fus,U,_,_,_,w⟩ := IsWeaklyTerminalBraidedQuotient.exists k C
  apply (w.iff_dimension_eq d).mpr
  exact ((div_le_div_iff_of_pos_left
    (lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k C))
    (lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k P))
    (lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k D))).mp
      (h U w.dominant)).antisymm (w.dimension_le d)

end IsDominant

end CatLib
