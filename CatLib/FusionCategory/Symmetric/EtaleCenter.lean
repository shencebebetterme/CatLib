/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:19:23 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TannakianClasses
public import CatLib.FusionCategory.Grading.TransparentStabilizer
public import CatLib.FusionCategory.EtaleSubcategory
public import CatLib.FusionCategory.Symmetric.EtaleParity

/-! # A single Tannakian subcategory for all transparent étale algebras

Apply the positive parity correction inside the Müger center. Its even
part contains every étale algebra of the center, including disconnected
ones. This supplies one representation embedding before choosing any
algebra or dominant functor.

See Davydov–Müger–Nikshych–Ostrik, [Remark 3.23](https://arxiv.org/pdf/1009.2117v2#page=14).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ClosedSimpleClasses
open scoped Classical
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- A positive parity correction is trivial on every Tannakian subcategory.
An odd simple object would have a strictly negative symmetric dimension. -/
theorem Parity.contains_tannakian {C : Type*} [Category* C]
    [SymmetricFusionCategory k C] [Fintype (SimpleClass C)] (p : Parity C)
    (hp : letI := p.koszul k; IsPositiveSymmetricOver k C)
    {S : ClosedSimpleClasses k C} (h : S.Tannakian) :
    S ≤ (p.grading k).neutralClasses := by
  intro i hi
  rcases Int.units_eq_one_or ((p.grading k).degree i) with e | e
  · exact e
  obtain ⟨n,hn,neg⟩ := p.dimension_odd k hp (((p.grading k).component_simple_rep _ i).mpr e)
    (Simple.not_isZero _)
  obtain ⟨d,hd⟩ := h.2 _ ((S.simple_rep i).mpr hi)
  rw [← symmetricDimension_eq_drinfeldDimension] at hd
  have eq : (d : k) + n = 0 := by rw [← hd,neg,neg_add_cancel]
  rw [← Nat.cast_add,Nat.cast_eq_zero] at eq
  omega

variable (C : Type*) [Category* C] [BraidedFusionCategory k C]

/-- The largest Tannakian subcategory of the Müger center contains every
transparent étale algebra. This holds even when the center is fermionic. -/
theorem ClosedSimpleClasses.exists_greatest_transparent_tannakian
    [Fintype (SimpleClass C)] :
    ∃ S : ClosedSimpleClasses k C,
      IsGreatest {T : ClosedSimpleClasses k C | T ≤ (⊤ : ClosedSimpleClasses k C).centralizer ∧
        T.Tannakian} S ∧
      ∀ (A : C) [MonObj A], IsEtaleAlgebraObject A → (∀ X, Centralizes X A) →
        S.property A := by
  let Z := (⊤ : ClosedSimpleClasses k C).centralizer
  let := Z.symmetryOfTransparent le_rfl
  let := SymmetricFusionCategory.ofExisting k Z.Category
  let := SimpleClass.fintype k Z.Category
  obtain ⟨p,hp⟩ := exists_positive_symmetry_over k Z.Category
  let N := (p.grading k).neutralClasses
  let := SymmetricFusionCategory.ofExisting k N.Category
  let j : LinearBraidedEmbedding k N.Category C :=
    { F := N.property.ι ⋙ Z.property.ι,
      ff := N.property.fullyFaithfulι.comp Z.property.fullyFaithfulι }
  let S := FusionImage.classes k j.F j.ff
  have sub : S ≤ Z := by
    apply (property_le_iff ..).mp
    intro X hx
    obtain ⟨V,⟨i⟩⟩ := (FusionImage.property k j.F j.ff X).mp hx
    exact Z.property.prop_of_iso i V.obj.property
  have mem {X : C} (z : Z.property X) (n : N.property ⟨X,z⟩) : S.property X :=
    (FusionImage.property k j.F j.ff X).mpr ⟨⟨⟨X,z⟩,n⟩,⟨Iso.refl X⟩⟩
  refine ⟨S,⟨⟨sub,tannakian_image j (p.neutral_isTannakian_over k hp)⟩,?_⟩,?_⟩
  · rintro T ⟨tz,tt⟩
    let : Z.property.ι.PreservesMonomorphisms :=
      Z.property.preservesMonomorphisms_ι_of_isNormalEpiCategory
    have le := p.contains_tannakian k hp (tt.comap Z.property.ι)
    apply (property_le_iff ..).mp
    intro X hx
    have z : Z.property X := (property_le_iff ..).mpr tz X hx
    exact mem z ((property_le_iff ..).mpr le _ ((T.comapTensor_property Z.property.ι
      (⟨X,z⟩ : Z.Category)).mpr hx))
  · intro A m et tr
    have z : Z.property A := by
      unfold Z
      rw [centralizer,centralizerClasses_property,property_top]
      exact fun X _ => (tr X).symm
    let := restrictMonObj Z.property z
    exact mem z (p.etale_neutral k hp (Z.restrictEtaleAlgebra et z))

/-- One transparent representation embedding works simultaneously for
all transparent étale algebras. -/
theorem exists_transparent_etale_representation :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (F : FDRep k G ⥤ C)
      (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k) (_ : F.Full) (_ : F.Faithful),
      (∀ V X, Centralizes X (F.obj V)) ∧
      ∀ (A : C) [MonObj A], IsEtaleAlgebraObject A → (∀ X, Centralizes X A) →
        F.essImage A := by
  let := SimpleClass.fintype k C
  obtain ⟨S,⟨⟨c,t⟩,_⟩,mem⟩ := exists_greatest_transparent_tannakian k C
  obtain ⟨G,g,fin,F,b,a,l,full,faith,im,tr,_⟩ :=
    S.exists_transparent_presentation c ((S.tannakian_iff t.1).mp t)
  exact ⟨G,g,fin,F,b,a,l,full,faith,tr,fun A _ h z => (im A).mpr (mem A h z)⟩

end CatLib
