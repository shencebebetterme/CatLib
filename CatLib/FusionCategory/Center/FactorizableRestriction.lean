/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:00:13 +08:00
-/
module

public import CatLib.FusionCategory.Center.RestrictionAction
public import CatLib.TensorCategory.DeligneSymmetry
public import CatLib.TensorCategory.Center.Factorizable

/-! # Restriction is an isomorphism for factorizable braided categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Category Functor.LaxMonoidal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MultitensorCategory k C]
    [BraidedCategory C] {A : Type*} [Category* A] [Abelian A] [Linear k A]
    {T : DeligneTensorProduct.{v,max u v} k C C A} (h : IsFactorizable k C T)
attribute [local instance] centerRigid pairSourceBraiding pairFunctorBraided
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)
local notation "L" => Prod.sectL C (𝟙_ C)
local notation "R" => Prod.sectR (𝟙_ C) C

/-- Regard the center itself as the Deligne product, with the two
central sections as the factors. -/
def centerProduct (h : IsFactorizable k C T) :
    DeligneTensorProduct.{v,max u v} k C C (Center C) := by
  let : (centerLift k C T).IsEquivalence := h
  let e := (centerLift k C T).asEquivalence
  let : e.functor.Linear k := (T.lift (centralPairBilinear k C)).property.2
  let a : C ≌ C := CategoryTheory.Equivalence.refl
  let : a.functor.Linear k := inferInstanceAs ((𝟭 C).Linear k)
  exact T.ofSquare a a e (centralPairBilinear k C) (T.liftIso (centralPairBilinear k C)).symm

include h in
theorem restriction_injective : Function.Injective (restrictionHom k C) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨a,t⟩ w
  induction a using Quotient.inductionOn with
  | _ F =>
    have p := (mem_trivialOn k (P) F).mp t
    have n := (mem_trivialOn k (N) F).mp ((restriction_eq_one_iff _).mp w)
    have b := MonoidallyIsomorphic.pair_comp (P) (N) F.equiv.functor p n
    let S := centerProduct h
    let : S.tensor.obj.Monoidal := show (pairFunctor C).Monoidal from inferInstance
    apply Subtype.ext
    change of F = of (LinearBraidedEquivalence.refl (k := k) (C := Center C))
    apply of_eq_iff.mpr
    exact S.monoidallyIsomorphic_of_exterior (F := F.equiv.functor) (G := 𝟭 (Center C))
      (b.trans (MonoidallyIsomorphic.rightUnitor _).symm)

@[instance_reducible] def second_braided (G : LinearBraidedEquivalence k C C) :
    ((𝟭 C).prod G.equiv.functor).Braided := by
  refine { (inferInstance : ((𝟭 C).prod G.equiv.functor).Monoidal) with braided := ?_ }
  intro X Y
  apply Prod.ext
  · exact (id_comp _).trans (comp_id _).symm
  · let H := G.reverse
    let := reverseBraiding C
    exact Functor.LaxBraided.braided (F := H.equiv.functor) X.2 Y.2

include h in
theorem extend_second (G : LinearBraidedEquivalence k C C) :
    ∃ H : LinearBraidedEquivalence k (Center C) (Center C),
      MonoidallyIsomorphic (pairFunctor C ⋙ H.equiv.functor)
        ((P).prod (G.equiv.functor ⋙ N) ⋙ tensor (Center C)) := by
  let S := centerProduct h
  let Q := S.reindexRight G.equiv
  let : S.tensor.obj.Braided := pairFunctorBraided C
  let := second_braided G
  let : Q.tensor.obj.Braided :=
    show ((𝟭 C).prod G.equiv.functor ⋙ pairFunctor C).Braided from inferInstance
  obtain ⟨H,t⟩ := S.braided_comparison Q
  have u : MonoidallyIsomorphic (𝟭 C ⋙ P) (P) :=
    ⟨(P).leftUnitor,inferInstanceAs (NatTrans.IsMonoidal (P).leftUnitor.hom)⟩
  have w := MonoidallyIsomorphic.prod _ _ u (MonoidallyIsomorphic.refl (G.equiv.functor ⋙ N))
  exact ⟨H,t.trans <| (MonoidallyIsomorphic.assoc ((𝟭 C).prod G.equiv.functor)
    ((P).prod (N)) (tensor (Center C))).symm.trans (w.whiskerRight _)⟩


include h in
theorem restriction_surjective : Function.Surjective (restrictionHom k C) := by
  intro g
  induction g using Quotient.inductionOn with
  | _ G =>
    obtain ⟨H,t⟩ := extend_second h G
    have p : of H ∈ trivialOn k (P) := by
      apply (mem_trivialOn k (P) H).mpr
      exact ((MonoidallyIsomorphic.pair_left (P) (N)).symm.whiskerRight _).trans <|
        (MonoidallyIsomorphic.assoc _ _ _).trans <|
        (t.whiskerLeft (L)).trans (MonoidallyIsomorphic.pair_left _ _)
    refine ⟨⟨of H,p⟩,(restriction_eq_iff _ _).mpr ⟨H,G,rfl,rfl,?_⟩⟩
    exact ((MonoidallyIsomorphic.pair_right (P) (N)).symm.whiskerRight _).trans <|
      (MonoidallyIsomorphic.assoc _ _ _).trans <|
      (t.whiskerLeft (R)).trans (MonoidallyIsomorphic.pair_right _ _)

/-- The autoequivalence form of Corollary 4.6. No semisimplicity is needed. -/
def factorizableRestriction (h : IsFactorizable k C T) :
    trivialOn k (P) ≃* BraidedAutEquivClass k C :=
  MulEquiv.ofBijective (restrictionHom k C) ⟨restriction_injective h,restriction_surjective h⟩


/-- Corollary 4.8 for every factorizable braided multitensor category.
The action is conjugation by induction and the boundary is restriction. -/
def factorizableCrossedModule (h : IsFactorizable k C T) :
    CrossedModule (trivialOn k (P)) (BraidedAutEquivClass k C) :=
  crossedModuleOfInjective k C (restriction_injective h)

end CatLib.FusionCenter
