/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:21:01 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MonodromyParity
public import CatLib.Modular.OrderTwoRows
public import CatLib.Modular.AlgebraicGaussSums
public import CatLib.Modular.DataEquiv
public import CatLib.TensorCategory.Ribbon.ParameterizedData

/-! # Translation by a self-inverse simple object with trivial twist

Multiplying the ribbon by the monodromy parity of such an object
translates both axes of the S-matrix and translates the twists by the
same permutation. This does not require positivity or modularity.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Regard a parity as a parameter for changing a ribbon structure. -/
def Parity.ribbonParameter {C : Type*} [Category* C] [MonoidalCategory C]
    (p : Parity C) : ↥(RibbonStructure.involutiveTensorAut C) :=
  ⟨⟨p.natIso⟩,p.natIso_isMonoidal,(RibbonStructure.selfInverse_iff_square _).mpr p.square⟩

namespace RibbonStructure

variable {C : Type*} [Category* C]

section
variable (k : Type*) [Field k] [IsAlgClosed k] [BraidedFusionCategory k C]
    (r : RibbonStructure C) (a : ↥(involutiveTensorAut C))

/-- Weighting each Hopf link by both twists eliminates all dependence
on the parameter of the ribbon structure. -/
theorem twist_mul_sMatrix_parameterize (i j : SimpleClass C) :
    twistScalar k (r.parameterize a) i * twistScalar k (r.parameterize a) j *
      (r.parameterize a).sMatrix k i j =
    twistScalar k r i * twistScalar k r j * r.sMatrix k i j := by
  have square (X : C) :
      (r.parameterize a).θ.hom.app X ≫ (r.parameterize a).θ.hom.app X =
        r.θ.hom.app X ≫ r.θ.hom.app X := by
    let t := a.val.asIso
    have eq : t.hom.app X ≫ r.θ.hom.app X = r.θ.hom.app X ≫ t.hom.app X :=
      r.θ.hom.naturality _
    change (r.θ.hom.app X ≫ t.hom.app X) ≫ r.θ.hom.app X ≫ t.hom.app X = _
    rw [Category.assoc,← Category.assoc (t.hom.app X),eq,Category.assoc,
      (selfInverse_iff_square t).mp a.property.2 X]
    erw [Category.comp_id]
  rw [twist_mul_sMatrix_over,twist_mul_sMatrix_over]
  apply congrArg (TensorCategory.unitEndEquiv (C := C) (k := k)).symm
  change (r.parameterize a).trace ((r.parameterize a).θ.hom.app (i.rep ⊗ j.rep)) =
    r.trace (r.θ.hom.app (i.rep ⊗ j.rep))
  apply End.ext
  rw [trace_eq_closure,trace_eq_closure]
  erw [square (i.rep ⊗ j.rep)]
  rfl

end

variable [BraidedFusionCategory ℂ C] (r : RibbonStructure C) (x : SimpleClass C)
    (hx : Nonempty (x.rep ⊗ x.rep ≅ 𝟙_ C)) (ht : twistScalar ℂ r x = 1)

local notation "P" => tensorSimplePerm x.rep hx.some

theorem tensorSimplePerm_unit : (P) (fusionUnitClass ℂ) = x := by
  let e := tensorSimplePermRep x.rep hx.some (fusionUnitClass ℂ) ≪≫
    whiskerLeftIso x.rep (fusionUnitClassRepIso ℂ) ≪≫ ρ_ x.rep
  exact ((P) (fusionUnitClass ℂ)).of_rep.symm.trans
    ((SimpleClass.of_eq_iff.mpr ⟨e⟩).trans x.of_rep)

/-- Modify the ribbon structure by monodromy with a self-inverse simple. -/
def translate : RibbonStructure C := r.parameterize (monodromyParity hx).ribbonParameter

include ht in
theorem translate_twist (i : SimpleClass C) :
    twistScalar ℂ (r.translate x hx) i = twistScalar ℂ r ((P) i) := by
  symm
  apply twistScalar_of_iso r _ (tensorSimplePermRep x.rep hx.some i)
  have m : (doubleBraiding x.rep i.rep).hom = x.rep ◁ (monodromyParity hx).app i.rep :=
    (TensorIdentityAut.ofInvertible_spec ⟨x.rep,hx,hx⟩ _).symm
  have h : (monodromyParity hx).app i.rep ≫ r.θ.hom.app i.rep =
      (r.translate x hx).θ.hom.app i.rep := r.θ.hom.naturality _
  rw [r.tensor,← twistScalar_smul_id ℂ r x,ht,one_smul,m,id_tensorHom,← whiskerLeft_comp,
    h,← twistScalar_smul_id ℂ (r.translate x hx) i,MonoidalLinear.whiskerLeft_smul,whiskerLeft_id]

include ht in
theorem translate_entry (i j : SimpleClass C) :
    (r.translate x hx).sMatrix ℂ i j = r.sMatrix ℂ ((P) i) ((P) j) := by
  have h := r.twist_mul_sMatrix_parameterize ℂ (monodromyParity hx).ribbonParameter i j
  change twistScalar ℂ (r.translate x hx) i * twistScalar ℂ (r.translate x hx) j *
    (r.translate x hx).sMatrix ℂ i j = _ at h
  rw [r.translate_twist x hx ht,r.translate_twist x hx ht] at h
  exact mul_left_cancel₀ (mul_ne_zero (Vafa.twistUnit ℂ r ((P) i)).ne_zero
    (Vafa.twistUnit ℂ r ((P) j)).ne_zero)
    (h.trans (twist_mul_sMatrix_orderTwo r x.rep hx.some i j).symm)

include ht in
theorem translate_data :
    TensorCategory.HaveSameModularData ℂ (r.translate x hx).θ r.θ :=
  ⟨(r.translate x hx).premodular ℂ,r.premodular ℂ,P,
    fun i j => (r.translate_entry x hx ht i j).symm,fun i => (r.translate_twist x hx ht i).symm⟩

end RibbonStructure
end CatLib
