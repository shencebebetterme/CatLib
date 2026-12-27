/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:35:35 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardSector
public import CatLib.FusionCategory.Grading.PicardTriple
public import CatLib.TensorCategory.Module.TriplePullCoherence

/-! # Associativity of the relative products of Picard sectors

The monoidal functor axiom becomes an equality of central translations.
On invertible sectors this detects the existence of balanced reassociations
between the two iterated relative products.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

namespace FusionCenter.CoherentTransport
variable {k : Type*} [Field k] {C B : Type*} [Category* C] [Category* B] [BraidedFusionCategory k C] [MonoidalCategory B]
    {T : B ⥤ Center C ⥤ Center C} [∀ X, (T.obj X).Monoidal]
    (S : CoherentTransport T) {M N P L R X : B}

/-- Associative squares of multiplication maps remain associative when
evaluated as transports on the center. -/
theorem mul_assoc_of_square
    (a : M ⊗ N ⟶ L) (b : L ⊗ P ⟶ X) (c : N ⊗ P ⟶ R) (d : M ⊗ R ⟶ X)
    (e : a ▷ P ≫ b = (α_ M N P).hom ≫ M ◁ c ≫ d) (Z : Center C) :
    (T.obj P).map ((S.mul M N).hom.app Z ≫ (T.map a).app Z) ≫
      (S.mul L P).hom.app Z ≫ (T.map b).app Z =
      ((S.mul N P).hom.app ((T.obj M).obj Z) ≫ (T.map c).app ((T.obj M).obj Z)) ≫
        (S.mul M R).hom.app Z ≫ (T.map d).app Z := by
  have h := S.natural a (𝟙 P) Z
  have j := S.natural (𝟙 M) c Z
  rw [CategoryTheory.Functor.map_id,NatTrans.id_app,Category.id_comp,tensorHom_id] at h
  rw [CategoryTheory.Functor.map_id,NatTrans.id_app,CategoryTheory.Functor.map_id,Category.id_comp,id_tensorHom] at j
  have q := NatTrans.congr_app (congrArg T.map e) Z
  simp only [Functor.map_comp, NatTrans.comp_app] at q
  rw [Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% h, q,
    reassoc_of% (S.assoc M N P Z), reassoc_of% j]

end FusionCenter.CoherentTransport

section
variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (F : A ⥤ B) [F.Monoidal] {M N P L R X : A}

/-- A strong monoidal functor transports the associativity square, even
when all four multiplication maps use arbitrary target identifications. -/
theorem map_associative_square
    (a : M ⊗ N ⟶ L) (b : L ⊗ P ⟶ X) (c : N ⊗ P ⟶ R) (d : M ⊗ R ⟶ X)
    (e : a ▷ P ≫ b = (α_ M N P).hom ≫ M ◁ c ≫ d) :
    (μ F M N ≫ F.map a) ▷ F.obj P ≫ μ F L P ≫ F.map b =
      (α_ (F.obj M) (F.obj N) (F.obj P)).hom ≫
        F.obj M ◁ (μ F N P ≫ F.map c) ≫ μ F M R ≫ F.map d := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp, e]
  rw [Functor.map_comp, associativity_assoc]

end

namespace PicardModule
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type*} [Group G] (nd : IsMugerNondegenerate C)
    (F : Discrete G ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]

local notation "S" a => F.obj (Discrete.mk a)

/-- The translation induced by a sector pairing is precisely the tensorator
composed with the coherent comparison of the chosen relative product. -/
theorem sectorTensor_realizes (a b : G) :
    letI := monoidal k C nd
    (sectorTensor.{u,z} nd F a b).Realizes (S a).translation (S b).translation
      (S (a*b)).translation ((coherentTransport.{u,z} nd).mul (S a) (S b) ≪≫ (transportFunctor.{u,z} k C).mapIso
        (asIso (μ F (Discrete.mk a) (Discrete.mk b)))) := by
  let := monoidal k C nd
  let M := (S a).product (S b)
  let N := S (a*b)
  let J := M.bimoduleEquivalence N (sectorEquivalence.{u,z} nd F a b)
  let := M.fusionBimodule.functor_linear N.fusionBimodule J.functor
  have w : asIso (μ F (Discrete.mk a) (Discrete.mk b)) =
      asIso (ofEquivalence (sectorEquivalence.{u,z} nd F a b)) :=
    Iso.ext (sectorEquivalence_spec.{u,z} nd F a b).symm
  rw [w]
  exact (relativeProduct_realizes.{u,z} nd (S a) (S b)).changeTarget
    (P' := N.fusionBimodule) (f' := N.translation)
    (M.translation.changeIso N.translation J) J (M.translation.changeIso_preservedBy N.translation J)

/-- A product with the output labelled by a specified degree. -/
def sectorTensorTo {a b c : G} (e : c = a*b) :
    BimoduleTensorProduct.{u,max z u} k C C C (S a).fusionBimodule.carrier
      (S b).fusionBimodule.carrier (S c).fusionBimodule.carrier := by
  rw [e]
  exact sectorTensor.{u,z} nd F a b

theorem sectorTensorTo_realizes {a b c : G} (e : c = a*b) :
    letI := monoidal k C nd
    (sectorTensorTo.{u,z} nd F e).Realizes (S a).translation (S b).translation (S c).translation
      ((coherentTransport.{u,z} nd).mul (S a) (S b) ≪≫ (transportFunctor.{u,z} k C).mapIso
        (asIso (μ F (Discrete.mk a) (Discrete.mk b) ≫ F.map (Discrete.eqToHom' e.symm)))) := by
  let := monoidal k C nd
  subst c
  have h : asIso (μ F (Discrete.mk a) (Discrete.mk b) ≫ F.map (Discrete.eqToHom' (rfl : a*b = a*b))) =
      asIso (μ F (Discrete.mk a) (Discrete.mk b)) := by
    apply Iso.ext
    exact (congrArg (μ F (Discrete.mk a) (Discrete.mk b) ≫ ·)
      (F.map_id (Discrete.mk (a*b)))).trans (Category.comp_id _)
  rw [h]
  exact sectorTensor_realizes.{u,z} nd F a b

/-- For any compatible labelling of a triple, the two products have a
reassociation respecting both outer actions and both middle balancings. -/
theorem sectorTensorTo_reassociation {a b c l r t : G} (i : l = a*b) (j : t = l*c)
    (o : r = b*c) (s : t = a*r) :
    let U := sectorTensorTo.{u,z} nd F i
    let V := sectorTensorTo.{u,z} nd F j
    let W := sectorTensorTo.{u,z} nd F o
    let Q := sectorTensorTo.{u,z} nd F s
    ∃ α : U.tensor.obj.tripleLeft V.tensor.obj ≅ W.tensor.obj.tripleRight Q.tensor.obj,
      BalancedBifunctor.IsReassociation U.outer V.outer W.outer Q.outer α := by
  let := monoidal k C nd
  refine ((sectorTensorTo_realizes.{u,z} nd F i).reassociation_iff
    (sectorTensorTo_realizes.{u,z} nd F j) (sectorTensorTo_realizes.{u,z} nd F o)
    (sectorTensorTo_realizes.{u,z} nd F s) (hasInverse.{u,z} (S t))).mpr ?_
  have h := map_associative_square F
    (M := Discrete.mk a) (N := Discrete.mk b) (P := Discrete.mk c)
    (L := Discrete.mk l) (R := Discrete.mk r) (X := Discrete.mk t)
    (Discrete.eqToHom' i.symm) (Discrete.eqToHom' j.symm)
    (Discrete.eqToHom' o.symm) (Discrete.eqToHom' s.symm) (Subsingleton.elim _ _)
  exact (coherentTransport.{u,z} nd).mul_assoc_of_square _ _ _ _ h

end PicardModule

namespace PicardModule
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type*} [Group G] (nd : IsMugerNondegenerate C)
    (F : Discrete G ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]
    {H : Type u} [Group H] (ι : H →* G)
local notation "A" a => F.obj (Discrete.mk (ι a))

/-- The original sector products and a multiplication system agree via a
single family of equivalences. -/
def IsSectorMultiplication (P : PicardMultiplication k H C) : Prop :=
  ∃ J : ∀ g, BimoduleCategoryEquivalence C C (P.piece g).carrier (A g).fusionBimodule.carrier,
    ∀ g h, (P.product g h).IsProductMap (restrictedTensor nd F ι g h) (J g) (J h) (J (g*h))

/-- Every normalization of a Picard-valued action admits simultaneous
balanced reassociations. -/
theorem IsSectorMultiplication.reassociation {P : PicardMultiplication k H C}
    (h : IsSectorMultiplication nd F ι P) :
    ∃ α : P.Reassociation, P.CompatibleReassociation α := by
  obtain ⟨J,q⟩ := h
  have w {a b c : H} (r : a*b = c) :
      (P.productTo r).IsProductMap
        (sectorTensorTo.{u,u+1} nd F ((congrArg ι r.symm).trans (map_mul ι a b)))
        (J a) (J b) (J c) := by
    subst c
    exact q a b
  let j {a b c : H} (r : a*b = c) :
      BalancedBifunctor.PairChange (P.productTo r).outer
        (sectorTensorTo.{u,u+1} nd F ((congrArg ι r.symm).trans (map_mul ι a b))).outer
        (J a).functor (J b).functor (J c).functor :=
    ⟨(w r).choose, (w r).choose_spec⟩
  have ex (a b c : H) : ∃ α : P.tripleLeft a b c ≅ P.tripleRight a b c,
      BalancedBifunctor.IsReassociation (P.product a b).outer
        (P.productTo (mul_assoc a b c)).outer (P.product b c).outer (P.product a (b*c)).outer α := by
    obtain ⟨α,hα⟩ := sectorTensorTo_reassociation.{u,u+1} nd F (map_mul ι a b)
      ((congrArg ι (mul_assoc a b c).symm).trans (map_mul ι (a*b) c))
      (map_mul ι b c) (map_mul ι a (b*c))
    exact ⟨_, (j (a := a) (b := b) rfl).pull_compatible (j (mul_assoc a b c))
      (j (a := b) (b := c) rfl) (j (a := a) (b := b*c) rfl)
      (J (a*(b*c))).toEquivalence.fullyFaithfulFunctor α hα⟩
  choose α hα using ex
  exact ⟨α,hα⟩

end PicardModule

end CatLib
