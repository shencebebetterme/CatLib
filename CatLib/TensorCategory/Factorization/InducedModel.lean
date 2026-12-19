/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:52:42 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Classes
public import CatLib.TensorCategory.Factorization.CompareActions
public import CatLib.TensorCategory.Module.TransportMark
public import CatLib.TensorCategory.RelativeSequence.MarkedOrbit

/-! # Marked models of the induced action -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
open RelativeSequence.ExteriorRight
attribute [local instance] reverseAbelian
set_option backward.isDefEq.respectTransparency false
open RelativeSequence IdentityLineator
variable {k : Type v} [Field k] {A C M Q : Type*} {W : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M]
    [Category.{v} Q] [Category.{v} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C] [FiniteTensorCategory k Q]
    [Abelian M] [Linear k M] [Abelian W] [Linear k W]
    [MonoidalLeftAction A M]
    (X : Diagram k C A) (c : DualModel k C C Q)
    (S : DeligneTensorProduct.{v,v+1} k Q M W)
set_option quotPrecheck false
local notation "J" => slice S
local notation "K" => firstFactor c ⋙ X.second

/-- The induced action on the fixed underlying Deligne product.
The two comparison data are the lineator at the unit and the
identification of the free generating family. -/
structure Induced where
  action : MonoidalLeftAction X.middle W
  linear : letI := action; LinearModuleCategory X.middle W k
  transitive : letI := action; TransitiveAction X.middle W
  marking : letI := action; letI := RestrictAction.action X.first W; (J).LeftLinear A
  pair : letI := action
         letI := RestrictAction.action (K) W
         FreeModulePresentation.pair Qᴹᵒᵖ (J) ≅ ((unmopFunctor Q).prod (𝟭 M)) ⋙ S.tensor.obj
  /-- An explicit lineator allows a dualized quotient to retain its
  original constraints. The free presentation supplies the default. -/
  right : letI := action
          @Functor.LeftLinear W W _ _ (𝟭 W) Qᴹᵒᵖ _ _ (rightAction S)
            (RestrictAction.action (K) W) :=
    letI := action
    letI := linear
    rightComparison S (K) (J) pair

variable [IsAlgClosed k] {X c S} {Y : Diagram k C A}
    (x : Induced X c S) (y : Induced Y c S)
    (H : X.middle ⥤ Y.middle) [H.Monoidal] [H.Linear k] [H.IsEquivalence]
    (p : X.first ⋙ H ≅ Y.first) [p.hom.IsMonoidal]
    (q : X.second ⋙ H ≅ Y.second) [q.hom.IsMonoidal]
local notation "I" => (letI := x.action; markedSlice (T := S) (i := X.first) x.marking)
local notation "T₀" => (letI := y.action; RestrictAction.action H W)
local notation "V" => firstFactor c ⋙ Y.second
local notation "Z" => rightAction S

theorem Induced.orbit :
    letI := x.action
    letI := x.linear
    (ExtensionLift.orbit X.first (I)).IsEquivalence := by
  let := x.action
  let := x.linear
  exact X.exact.reverse.induced_orbit c S (I) x.pair

def Induced.sliceIso (a : A) (m : M) :
    letI := x.action
    X.first.obj a ⊙ₗ (J).obj m ≅ (J).obj (a ⊙ₗ m) := by
  let := x.action
  let := RestrictAction.action X.first W
  let := x.marking
  exact μₗIso (J) a m

def Induced.freeIso (u : Qᴹᵒᵖ) (n : W) :
    letI := x.action
    (K).obj u ⊙ₗ n ≅ (letI := rightAction S; u ⊙ₗ n) := by
  let := x.action
  exact iso (Z) (RestrictAction.action (K) W) x.right u n


include p q in
/-- Changing the middle presentation preserves both markings simultaneously. -/
theorem Induced.compare :
    ∃ z : @Functor.LeftLinear W W _ _ (𝟭 W) X.middle _ _ x.action (T₀),
      (∀ a m, (iso x.action (T₀) z (X.first.obj a) ((J).obj m)).hom ≫ (x.sliceIso a m).hom =
        (letI := y.action; p.hom.app a ⊵ₗ (J).obj m) ≫ (y.sliceIso a m).hom) ∧
      ∀ u n, (iso x.action (T₀) z ((K).obj u) n).hom ≫ (x.freeIso u n).hom =
        (letI := y.action; q.hom.app ((firstFactor c).obj u) ⊵ₗ n) ≫ (y.freeIso u n).hom := by
  let := y.action
  let := y.linear
  let := x.action
  let := x.linear
  let : H.Additive := H.additive_of_preserves_binary_products
  let : IsTensorFunctor k H := { exactSeq := fun _ h => h.map_of_exact _ }
  let t := RestrictAction.action H W
  have tl := RestrictAction.linearOfTensorFunctor H W k
  let b : (K) ⋙ H ≅ (V) := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (firstFactor c) q
  let : b.hom.IsMonoidal := by
    simp only [b,Iso.trans_hom,Functor.isoWhiskerLeft_hom]
    infer_instance
  obtain ⟨l,hl⟩ := MarkedTriangle.mark H X.first Y.first p (J) y.marking
  obtain ⟨d,hd⟩ := MarkedTriangle.compare H (K) (V) b (Z)
    (letI := x.action; RestrictAction.action (K) W) x.right y.right
  let I' := (letI := t; markedSlice (i := X.first) (T := S) l)
  obtain ⟨z,hz,hu⟩ := @Exact.compare_actions k _ _ A C M Q X.middle W _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ x.action x.linear X.first _ _ _ _ X.second _ _ _ _
    X.exact.reverse c S (I) W _ _ _ t tl I' (𝟭 W) d (Iso.refl (J)) x.pair
    ⟨inferInstanceAs (PreservesFiniteColimits (𝟭 W)),inferInstance⟩
  refine ⟨z,?_,?_⟩
  · intro a m
    have g := hu a m
    change (_ ≫ _) ≫ 𝟙 _ = (letI := t; X.first.obj a ⊴ₗ 𝟙 ((J).obj m)) ≫ _ at g
    rw [Category.comp_id,actionHomRight_id,Category.id_comp] at g
    exact g.trans (congrArg Iso.hom (hl a m))
  · intro u n
    refine (congrArg (fun f => f ≫ (x.freeIso u n).hom) (hz u n)).trans ?_
    have e := hd u n
    simp only [b,Iso.trans_hom,NatTrans.comp_app,Functor.associator_hom_app,
      Category.id_comp,Functor.isoWhiskerLeft_hom,Functor.whiskerLeft_app] at e
    exact e

end CatLib.FiniteFactorization
