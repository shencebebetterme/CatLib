/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:52:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedBraiding
public import CatLib.FusionCategory.Grading.FaithfulSimple
public import CatLib.CategoryTheory.Monoidal.RelativeDifference
public import CatLib.TensorCategory.Extension.TensorAut
public import Mathlib.CategoryTheory.HomCongr

/-! # Central coordinates on the crossings of a crossed product -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G] (γ : FusionGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component k C 1)

theorem commutative [BraidedCategory C] (s : γ.IsStrong) : IsMulCommutative G :=
  (fusionBasedRingData (C := C) k).faithfulGrading_isMulCommutative
    (fusionBasedRingData_isFusion k).2 γ s.faithful (fusionClassBasis_comm k)

/-- A choice of commutation with the neutral category for each generator. -/
abbrev Central := ∀ g, RelativeHalfBraiding (I) (P.X g)

def central [BraidedCategory C] : P.Central :=
  fun g => ((RelativeCenter.positive (I)).obj (P.X g)).2

variable (r : P.Central)

/-- Right translation identifies the neutral endomorphisms with the
endomorphisms in a chart. -/
def translateIso (g : G) (V W : D) :
    (V ≅ W) ≃ (V.obj ⊗ P.X g ≅ W.obj ⊗ P.X g) := by
  let := (P.inv g).isEquivalence_tensorRight
  exact (Functor.FullyFaithful.ofFullyFaithful ((I) ⋙ tensorRight (P.X g))).isoEquiv

def lineCross (g : G) (V : D) :
    (V ≅ V) ≃ (P.factors.second g ⊗ P.factors.first V ≅ P.factors.first V ⊗ P.factors.second g) :=
  ((P.translateIso g V V).trans (Iso.isoCongrLeft ((r g).β V).symm)).trans
    ((Functor.FullyFaithful.ofFullyFaithful (J)).isoEquiv
      (X := P.factors.second g ⊗ P.factors.first V)
      (Y := P.factors.first V ⊗ P.factors.second g)).symm

/-- The ratio of two central structures on the same generator. -/
def theta (s : P.Central) (g : G) : TensorIdentityAut (D) := by
  let := (P.inv g).isEquivalence_tensorRight
  exact ⟨Aut.of ((r g).difference (s g)), (inferInstance : ((r g).difference (s g)).hom.IsMonoidal)⟩

theorem theta_spec (s : P.Central) (g : G) (V : D) :
    (J).mapIso (P.lineCross r g V ((P.theta r s g).val.asIso.app V)) = (s g).β V := by
  let := (P.inv g).isEquivalence_tensorRight
  unfold lineCross
  rw [Equiv.trans_apply]
  refine Eq.trans ((Functor.FullyFaithful.ofFullyFaithful (J)).isoEquiv.apply_symm_apply _) ?_
  apply Iso.ext
  change ((r g).β V).hom ≫ _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact (r g).difference_spec (s g) V

variable [IsMulCommutative G]

def exchangeIso (g h : G) : (P.factor g h ≅ P.factor h g) ≃
    (P.factors.second g ⊗ P.factors.second h ≅ P.factors.second h ⊗ P.factors.second g) :=
  let e := eqToIso (congrArg P.X (mul_comm' g h))
  ((P.translateIso (g*h) (P.factor g h) (P.factor h g)).trans
    ((P.factorIso g h).isoCongr (whiskerLeftIso _ e ≪≫ P.factorIso h g))).trans
    ((Functor.FullyFaithful.ofFullyFaithful (J)).isoEquiv
      (X := P.factors.second g ⊗ P.factors.second h)
      (Y := P.factors.second h ⊗ P.factors.second g)).symm

/-- Lower and upper monoidal automorphisms and a map of neutral factors.
The lower entry is recorded using the inverse crossing. -/
@[ext] structure Tables where
  lower : G → TensorIdentityAut (γ.Component 1)
  upper : G → TensorIdentityAut (γ.Component 1)
  exchange (g h : G) : P.factor g h ≅ P.factor h g

def encode (t : P.Tables) : P.factors.Triple where
  lower i g := (P.lineCross r g i ((t.lower g).val.asIso.app i)).symm
  upper g i := P.lineCross r g i ((t.upper g).val.asIso.app i)
  exchange g h := P.exchangeIso g h (t.exchange g h)

theorem encode_injective : Function.Injective (P.encode r) := by
  intro s t e
  apply Tables.ext
  · funext g
    apply TensorIdentityAut.ext
    intro i
    exact congrArg Iso.hom ((P.lineCross r g i).injective
      (congrArg (fun a : P.factors.Triple => (a.lower i g).symm) e))
  · funext g
    apply TensorIdentityAut.ext
    intro i
    exact congrArg Iso.hom ((P.lineCross r g i).injective
      (congrArg (fun a : P.factors.Triple => a.upper g i) e))
  · funext g h
    exact (P.exchangeIso g h).injective (congrArg (fun a : P.factors.Triple => a.exchange g h) e)

end Frame
end CatLib.FusionGrading
