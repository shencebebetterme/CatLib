/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:39:30 +08:00
-/
module

public import CatLib.TensorCategory.FiniteSubcategory
public import CatLib.TensorCategory.ExactSequence.Embedding

/-! # Pullback and restriction of full tensor subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.IsTensorSubcategory
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 690000
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A B : Type*} [Category.{v} A] [Category.{v} B]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {S : ObjectProperty B} (s : IsTensorSubcategory S)

include s in
theorem ofIso {X Y : B} (e : X ≅ Y) (y : S Y) : S X :=
  s.subquotient ⟨_,e.hom,𝟙 _,inferInstance,inferInstance⟩ y

include s in
/-- Inverse images of tensor subcategories along tensor functors. -/
theorem pullback : IsTensorSubcategory (fun X => S (i.obj X)) := by
  let := TensorFunctor.limits (F := i) k
  let := TensorFunctor.colimits (F := i) k
  refine ⟨s.ofIso (Functor.Monoidal.εIso i).symm s.unit,?_,?_,?_,?_⟩
  · intro n V v
    exact s.ofIso (i.mapBiproduct V) (s.sum _ v)
  · rintro X Y ⟨Z,m,p,hm,hp⟩ y
    exact s.subquotient ⟨_,i.map m,i.map p,inferInstance,inferInstance⟩ y
  · intro X Y x y
    exact s.ofIso (Functor.Monoidal.μIso i X Y).symm (s.tensor x y)
  · intro X x
    exact ⟨s.ofIso (leftDualIso (mapExactPairing i (ᘁX) X) (HasLeftDual.exact (Y := i.obj X)))
        (s.dual x).1,
      s.ofIso (rightDualIso (mapExactPairing i X (Xᘁ)) (HasRightDual.exact (X := i.obj X)))
        (s.dual x).2⟩

variable {R : ObjectProperty A} (r : IsTensorSubcategory R)
    (m : ∀ X, R X → S (i.obj X))

/-- Restriction to full subcategories on both sides. -/
def restrict : R.FullSubcategory ⥤ S.FullSubcategory :=
  S.lift (R.ι ⋙ i) (fun X => m _ X.property)

instance restrictFull [i.Full] : (restrict i m).Full := by
  constructor
  intro X Y f
  exact ⟨R.homMk (i.preimage f.hom),S.hom_ext (i.map_preimage _)⟩

instance restrictAdditive : (restrict i m).Additive where
  map_add := by
    intros
    apply S.hom_ext
    exact i.map_add

instance restrictMonoidal [R.IsMonoidal] [S.IsMonoidal] : (restrict i m).Monoidal :=
  monoidalLift S (R.ι ⋙ i) (fun X => m _ X.property)

include r s in
theorem restrictTensor :
    letI := r.isMonoidal
    letI := s.isMonoidal
    letI := r.finiteTensorCategory k
    letI := s.finiteTensorCategory k
    IsTensorFunctor k (restrict i m) := by
  let := r.isMonoidal
  let := s.isMonoidal
  let := r.finiteTensorCategory k
  let := s.finiteTensorCategory k
  let := s.preservesFiniteLimits_ι
  let := s.preservesFiniteColimits_ι
  let := r.isTensorFunctor_inclusion k
  exact { map_injective := fun e => R.hom_ext (i.map_injective (congrArg S.ι.map e))
          map_smul := fun f a => S.hom_ext (i.map_smul a f.hom)
          exactSeq := fun T t => ShortExact.reflects_shortExact_of_faithful S.ι
            (IsTensorFunctor.exactSeq (k := k) (F := i) (T.map R.ι)
              (IsTensorFunctor.exactSeq (k := k) (F := R.ι) T t)) }

end CatLib.IsTensorSubcategory
