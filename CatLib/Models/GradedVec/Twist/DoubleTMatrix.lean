/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:29:46 +08:00
-/
module

public import CatLib.FusionCategory.Center.TwistComponents
public import CatLib.Models.GradedVec.Twist.DoubleCharacters

/-! # The twist of a twisted-double representation

The induced ribbon acts on the degree-a fibre by r_a. On the simple indexed
by ([g],π), its scalar is tr π(g) / dim π. We use the categorical balancing
coming from the dimension-one spherical normalization on Vec_G^ω.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter GradedVec
attribute [local instance] centerRigid fusionCategory_center
set_option backward.isDefEq.respectTransparency false
variable {G k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω)

namespace TwistedGradedVec
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

/-- The spherical center twist acts on every homogeneous vector by θ_Z(v_a) = r_a(v_a). -/
theorem twist_on_flux (Z : Center (TwistedGradedVec ω h)) (a : G)
    (v : Z.1.obj.obj ⟨a⟩) :
    ((centerRibbon h).θ.hom.app Z).f.hom.app ⟨a⟩ v = centralTransport Z a (a := a) rfl v := by
  let L : TwistedGradedVec ω h := line k a
  let i : L ⟶ Z.1 := fromLine v
  let j : L ⟶ Z.1 := fromLine (centralTransport Z a (a := a) rfl v)
  have : Simple L := inferInstanceAs (Simple (line k a))
  have cross : i ▷ L ≫ (Z.2.β L).hom = L ◁ j := by
    apply tensorLine_hom_ext (k := k) a a (X := L ⊗ Z.1)
    let x := pureTensor L.obj L.obj rfl (lineVector a) (lineVector a)
    change (Z.2.β L).hom.hom.app ⟨a*a⟩ ((i.hom ▷ L.obj).app ⟨a*a⟩ x) =
      (L.obj ◁ j.hom).app ⟨a*a⟩ x
    dsimp only [x]
    rw [whiskerRight_pureTensor,whiskerLeft_pureTensor]
    have hi : i.hom.app ⟨a⟩ (lineVector a) = v := fromLine_vector v
    have hj : j.hom.app ⟨a⟩ (lineVector a) = centralTransport Z a (a := a) rfl v :=
      fromLine_vector _
    rw [hi,hj]
    exact centralTransport_line Z a rfl v
  have eq := twist_on_simple_component k (normalizedPivot h) (centerRibbon h).toBraidingTwist
    (centerBraidingTwist_induced _) (normalizedPivot_simple h L) Z i j cross
  have ev := congrArg (fun f : L ⟶ Z.1 => f.hom.app ⟨a⟩ (lineVector a)) eq
  change ((centerRibbon h).θ.hom.app Z).f.hom.app ⟨a⟩ ((fromLine v).hom.app ⟨a⟩ (lineVector a)) =
    (fromLine _).hom.app ⟨a⟩ (lineVector a) at ev
  simpa only [fromLine_vector] using ev

end TwistedGradedVec

namespace TwistedDouble
open TwistedGradedVec
variable (n : IsNormalizedAssociator ω)

/-- Each g belongs to its own centralizer C_G(g). -/
def baseElement {H : Type*} [Group H] (g : H) : Subgroup.centralizer ({g} : Set H) :=
  ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩

/-- The diagonal T-entry of ([g],π) is the normalized projective character at g. -/
def labelT (z : SimpleLabel ω) : k :=
  LinearMap.trace k z.2.out.space (z.2.out.action.act (baseElement (classRep z.1))).toLinearMap /
    Module.finrank k z.2.out.space

/-- The action π(g) of the distinguished centralizer element is exactly the scalar
of the spherical twist on the corresponding simple object of Z(Vec_G^ω). -/
theorem baseElement_action (z : SimpleLabel ω) (v : z.2.out.space) :
    z.2.out.action.act (baseElement (classRep z.1)) v =
      twistScalar k (centerRibbon h) (centerClassification h n z) • v := by
  let g := classRep z.1
  let s := ConjugacySection.choose g
  let π := z.2.out.action
  let Z := s.inducedCenter π h
  let e := centerLabelIso h n z
  let t := twistScalar k (centerRibbon h) (centerClassification h n z)
  have scalar : (centerRibbon h).θ.hom.app Z = t • 𝟙 Z := by
    apply (cancel_epi e.hom).mp
    have eq : e.hom ≫ (centerRibbon h).θ.hom.app Z =
        (centerRibbon h).θ.hom.app (centerClassification h n z).rep ≫ e.hom :=
      (centerRibbon h).θ.hom.naturality e.hom
    rw [eq, ← twistScalar_smul_id k (centerRibbon h) (centerClassification h n z),
      Linear.smul_comp, Linear.comp_smul]
    exact congrArg (fun m => t • m) ((Category.id_comp e.hom).trans (Category.comp_id e.hom).symm)
  let w : PLift (IsConj g g) → z.2.out.space := fun _ => v
  have eq : s.transport π g (a := g) (b := g) rfl w = t • w := by
    refine Eq.trans (centralTransport_centerObject (X := Z.1) (s.induce π h) g rfl w).symm ?_
    change centralTransport Z g (a := g) rfl w = _
    rw [← twist_on_flux,scalar]
    rfl
  exact (s.transport_base π n (baseElement g) w).symm.trans (congrFun eq ⟨IsConj.refl g⟩)

/-- The categorical T-matrix has diagonal tr π(g) / dim π in the class-irrep basis. -/
theorem twistScalar_label (z : SimpleLabel ω) :
    twistScalar k (centerRibbon h) (centerClassification h n z) = labelT z := by
  have := z.2.out.irreducible.1
  have ne : (Module.finrank k z.2.out.space : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := k) (M := z.2.out.space)).ne'
  have eq : (z.2.out.action.act (baseElement (classRep z.1))).toLinearMap =
      twistScalar k (centerRibbon h) (centerClassification h n z) • LinearMap.id :=
    LinearMap.ext (baseElement_action h n z)
  rw [labelT,eq,map_smul,LinearMap.trace_id,smul_eq_mul,mul_div_cancel_right₀ _ ne]

end TwistedDouble
end CatLib
