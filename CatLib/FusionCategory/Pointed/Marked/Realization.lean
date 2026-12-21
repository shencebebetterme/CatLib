/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:05:57 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Self
public import CatLib.CategoryTheory.Semisimple.IdempotentFunctor

/-! # Lifting an injection or an isomorphism of pre-metric groups -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C D E : PointedBraidedFusion k}

abbrev arr (a : Arrow C D) : C ⟶ D := Quotient.mk' a

abbrev hom (i : LinearBraidedEmbedding k C.carrier D.carrier) : C ⟶ D :=
  arr (show Arrow C D from ⟨i.F⟩)

theorem units_embedding (i : LinearBraidedEmbedding k C.carrier D.carrier) :
    Function.Injective (units (hom (C := C) (D := D) i)) := by
  intro x y e
  obtain ⟨v⟩ := toSkeleton_eq_toSkeleton_iff.mp (show
    toSkeleton (i.F.obj (rep x)) = toSkeleton (i.F.obj (rep y)) from congrArg Units.val e)
  apply Units.ext
  simpa only [rep,toSkeleton_fromSkeleton_obj] using
    toSkeleton_eq_toSkeleton_iff.mpr ⟨i.ff.preimageIso v⟩

variable [IsAlgClosed k]

theorem full_of_injective (a : Arrow C D) (h : Function.Injective (units (arr a))) :
    a.F.Full := by
  let : Simple (𝟙_ C.carrier) := FusionCategory.simpleUnit k
  let : Simple (𝟙_ D.carrier) := FusionCategory.simpleUnit k
  let e : SimpleClass C.carrier ≃ U C :=
    simpleClassEquivTensorUnits ((inferInstance : PointedTensorCategory k C.carrier).pointed)
  have i (x : U C) : Nonempty (rep x ≅ (e.symm x).rep) := by
    apply toSkeleton_eq_toSkeleton_iff.mp
    rw [rep,toSkeleton_fromSkeleton_obj]
    exact congrArg Units.val (e.apply_symm_apply x).symm
  let d := SchurGenerators.ofFullyFaithful k (𝟭 C.carrier) (Functor.FullyFaithful.id _)
    (fun x : U C => rep x) e.symm (fun x => (i x).some) (split_of_isAlgClosed C.carrier k)
    (IsMultifusionCategory.semisimple (k := k))
  apply d.full_of_generators a.F
  intro x y
  change Function.Surjective (a.F.map : (rep x ⟶ rep y) → _)
  let (z : U C) : Simple (a.F.obj (rep z)) :=
    ((invertible _).of_iso (units_rep a z).some.symm).simple
  intro g
  by_cases eq : x = y
  · subst y
    obtain ⟨c,b⟩ := ((split_of_isAlgClosed D.carrier k) (a.F.obj (rep x))).2 (End.of g)
    refine ⟨c • 𝟙 _,?_⟩
    rw [Functor.map_smul,a.F.map_id]
    simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom b
  · refine ⟨0,(a.F.map_zero _ _).trans ?_⟩
    by_contra nz
    let := isIso_of_hom_simple (Ne.symm nz)
    exact eq (h (Units.ext (toSkeleton_eq_toSkeleton_iff.mpr ⟨asIso g⟩)))

theorem exists_embedding (p : U C →* U D) (e : ∀ x, scalar D (p x) = scalar C x)
    (h : Function.Injective p) :
    ∃ i : LinearBraidedEmbedding k C.carrier D.carrier, units (hom (C := C) (D := D) i) = p := by
  obtain ⟨f,t⟩ := units_full p e
  induction f using Quotient.inductionOn with | _ a =>
  let := full_of_injective a (t.symm ▸ h)
  let := a.isTensorFunctor
  exact ⟨{ F := a.F, ff := .ofFullyFaithful _ },t⟩

theorem exists_equivalence (p : U C ≃* U D) (e : ∀ x, scalar D (p x) = scalar C x) :
    ∃ v : LinearBraidedEquivalence k C.carrier D.carrier,
      units (isoOfEquivalence (C := C) (D := D) v).hom = p.toMonoidHom := by
  obtain ⟨i,t⟩ := exists_embedding p.toMonoidHom e p.injective
  obtain ⟨j,r⟩ := exists_embedding p.symm.toMonoidHom
    (fun x => by change scalar C (p.symm x) = _; rw [← e,p.apply_symm_apply]) p.symm.injective
  have y : hom (C := D) (D := C) j ≫ hom (C := C) (D := D) i = 𝟙 D := by
    apply units_injective
    exact MonoidHom.ext fun x => by rw [units_comp,t,r,units_id]; exact p.apply_symm_apply _
  obtain ⟨v,_⟩ := (show MonoidallyIsomorphic (j.F ⋙ i.F) (𝟭 D.carrier) from Quotient.exact y)
  let := i.ff.full
  let := i.ff.faithful
  let : i.F.EssSurj := ⟨fun X => ⟨j.F.obj X,⟨v.app X⟩⟩⟩
  let : i.F.IsEquivalence := {}
  exact ⟨{ equiv := i.F.asEquivalence, braided := i.braided, linear := i.linear, additive := i.additive },t⟩

end CatLib.PointedBraidedFusion
