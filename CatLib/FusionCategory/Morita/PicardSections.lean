/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:12:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TwoSided
public import CatLib.FusionCategory.BraidedAutAction
public import CatLib.FusionCategory.Morita.PicardComparison
public import CatLib.FusionCategory.Morita.PicardMonodromy
public import CatLib.FusionCategory.Morita.PicardTransportFunctor

/-! # The Picard boundary on the two sections of the center

The positive section is fixed. On the negative section, acting by the
boundary and then transporting across the module cancels the two actions.
On an automorphism these actions are monodromy and its inverse. The
cancellation permits a simultaneous natural choice of both comparisons.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory FusionCenter
open MonoidallyIsomorphic BraidedAutEquivClass
universe u z
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (max z u)) [Category.{u} C] [BraidedFusionCategory k C]

local notation "P" => Center.ofBraided C
local notation "R" => reverseBraided (A := C)

/-- Transport fixes the positive section naturally in the Picard module. -/
theorem exists_positiveSection :
    ∃ t : ∀ M : PicardModule k C, (P) ⋙ (transportFunctor.{u,z} k C).obj M ≅ (P),
      (∀ M, (t M).hom.IsMonoidal) ∧
      ∀ {M N} (f : M ⟶ N) X, ((transportFunctor.{u,z} k C).map f).app ((P).obj X) ≫ (t N).hom.app X =
        (t M).hom.app X := by
  let Q (M : PicardModule k C) :=
    {t : (P) ⋙ M.centralTransport ≅ (P) // t.hom.IsMonoidal}
  let W {M N} (p : Q M) (q : Q N) (f : M ⟶ N) :=
    Functor.whiskerLeft (P) ((transportFunctor.{u,z} k C).map f) ≫ q.val.hom = p.val.hom
  have base (M : PicardModule k C) :
      MonoidallyIsomorphic ((P) ⋙ M.centralTransport) (P) :=
    (mem_trivialOn k (P) _).mp M.positive
  obtain ⟨t, ht⟩ := Groupoid.exists_compatible_family Q W (by
    intro M N L p q r f g a b
    unfold W at *
    rw [Functor.map_comp, Functor.whiskerLeft_comp, Category.assoc, b, a]) (by
    intro M N i q
    let t := Functor.isoWhiskerLeft (P) ((transportFunctor.{u,z} k C).mapIso i)
    let u := q.val
    have : u.hom.IsMonoidal := q.property
    refine ⟨⟨t ≪≫ u, ?_⟩, rfl, ?_⟩
    · exact inferInstanceAs (NatTrans.IsMonoidal
        (Functor.whiskerLeft (P) ((transportFunctor.{u,z} k C).map i.hom) ≫ u.hom))
    · exact t.inv_hom_id_assoc u.hom)
    (fun M => ⟨_, (base M).choose_spec⟩) (by
      intro M f
      obtain ⟨e, rfl⟩ := ofEquivalence_surjective f
      apply NatTrans.ext
      funext X
      erw [NatTrans.comp_app, Functor.whiskerLeft_app, transportFunctor_map_aut,
        centralChange_lift, Category.id_comp])
  exact ⟨fun M => (t M).val, fun M => (t M).property, fun f X => NatTrans.congr_app (ht f) X⟩

variable (nd : IsMugerNondegenerate C)
local notation "E" => CategoryTheory.Equivalence.functor (boundaryEquivalence k C nd)
local notation "A" => BraidedAut.action (E)

/-- The boundary maps a loop to monodromy on the image of the
corresponding autoequivalence. -/
theorem boundary_map_app {M : PicardModule k C} (f : M ⟶ M) (X : C) :
    ((A).map f).app X =
      (TensorIdentityAut.monodromyHom C (M.autEquiv (Aut.of (asIso f)))).app
        (((A).obj M).obj X) := by
  let a := (E).mapAut M (Aut.of (asIso f))
  have h := BraidedAut.monodromy_index nd a
  rw [boundaryEquivalence_aut] at h
  exact (BraidedAut.toIdentityAut_app ((E).obj M) a X).symm.trans
    (congrArg (fun u => u.app (((A).obj M).obj X)) h.symm)

/-- The two actions on the negative section cancel on loops. -/
theorem negative_loop (M : PicardModule k C) (a : M ⟶ M) :
    (Functor.twoSided (A) (R) (transportFunctor.{u,z} k C)).map a = 𝟙 _ := by
  obtain ⟨e, rfl⟩ := ofEquivalence_surjective a
  apply NatTrans.ext
  funext X
  simp only [Functor.twoSided, NatTrans.hcomp_app, Functor.whiskerLeft_app, NatTrans.id_app]
  change _ ≫ M.centralTransport.map ((R).map (((A).map (ofEquivalence e)).app X)) = _
  erw [boundary_map_app k C nd, transportFunctor_map_aut, centralChange_negative]
  change M.centralTransport.map _ ≫ M.centralTransport.map _ = _
  rw [← Functor.map_comp, ← Functor.map_comp, TensorIdentityAut.inv_app,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- Acting by the Picard boundary identifies transport on the negative
section with the original section, naturally in every module equivalence. -/
theorem exists_negativeSection :
    ∃ t : ∀ M : PicardModule k C, (A).obj M ⋙ (R) ⋙ (transportFunctor.{u,z} k C).obj M ≅ (R),
      (∀ M, (t M).hom.IsMonoidal) ∧
      ∀ {M N} (f : M ⟶ N) X,
        ((transportFunctor.{u,z} k C).map f).app ((R).obj (((A).obj M).obj X)) ≫
          ((transportFunctor.{u,z} k C).obj N).map ((R).map (((A).map f).app X)) ≫ (t N).hom.app X =
        (t M).hom.app X := by
  apply Functor.exists_natural_twoSided (A) (R) (transportFunctor.{u,z} k C) _ (negative_loop.{u,z} k C nd)
  intro M
  exact M.boundary_transport (BraidedAut.toLinear ((E).obj M))
    (boundaryEquivalence_cls k C nd M).symm

end CatLib.PicardModule
