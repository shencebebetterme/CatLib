/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:53:43 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorTransgression
public import CatLib.Models.GradedVec.Twist.Gauge
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # Projective conjugation actions and half-braidings

Writing aˣ = x⁻¹ax, a right projective conjugation action has maps
r_x : V_a ≃ V_{aˣ} satisfying r_y r_x = θ_a(x,y) r_{xy}.
The crossing with a homogeneous vector w_x sends v_a ⊗ w_x to w_x ⊗ r_x(v_a).
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory MonoidalCategory
open scoped TensorProduct
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

/-- A θ-projective right G-action on a graded vector space. The relation a x = x b
identifies the transported fibre without choosing a normal form for its index. -/
structure ConjugationAction (ω : G → G → G → kˣ) (V : Discrete G ⥤ ModuleCat.{u} k) where
  /-- Transport along x from a to b = x⁻¹ax. -/
  transport {a b : G} (x : G) (p : a*x = x*b) : V.obj ⟨a⟩ ≃ₗ[k] V.obj ⟨b⟩
  /-- Composition of transport multiplies r_{xy} by θ_a(x,y). -/
  comp {a b c : G} (x y : G) (p : a*x = x*b) (q : b*y = y*c) (v : V.obj ⟨a⟩) :
    transport y q (transport x p v) =
      ((doubleTheta ω a x y : kˣ) : k) • transport (x*y) (by calc
        a*(x*y) = (a*x)*y := (mul_assoc ..).symm
        _ = x*(b*y) := by rw [p,mul_assoc]
        _ = (x*y)*c := by rw [q,mul_assoc]) v

namespace ConjugationAction
variable {V : Discrete G ⥤ ModuleCat.{u} k} (r : ConjugationAction ω V) (W : Discrete G ⥤ ModuleCat.{u} k)

theorem target_eq (a x : G) : a*x = x*rightConjugation x a := by
  simp [rightConjugation,← mul_assoc]

theorem source_eq (x b : G) : (MulAut.conj x b)*x = x*b := by simp [mul_assoc]

/-- The crossing V ⊗ W → W ⊗ V is obtained by applying r_x on the summand V_a ⊗ W_x. -/
def crossing : V ⊗ W ⟶ W ⊗ V :=
  Discrete.natTrans fun ⟨g⟩ => convolutionDesc V W fun a x p =>
    let t := rightConjugation x a
    ModuleCat.ofHom ((TensorProduct.comm k (V.obj ⟨a⟩) (W.obj ⟨x⟩)).toLinearMap) ≫
      ModuleCat.ofHom ((r.transport x (target_eq a x)).toLinearMap.lTensor (W.obj ⟨x⟩)) ≫
      convolutionι W V x t g ((target_eq a x).symm.trans p)

/-- The inverse crossing sends w_x ⊗ v_b to r_x⁻¹(v_b) ⊗ w_x. -/
def uncrossing : W ⊗ V ⟶ V ⊗ W :=
  Discrete.natTrans fun ⟨g⟩ => convolutionDesc W V fun x b p =>
    let a := MulAut.conj x b
    ModuleCat.ofHom ((TensorProduct.comm k (W.obj ⟨x⟩) (V.obj ⟨b⟩)).toLinearMap) ≫
      ModuleCat.ofHom ((r.transport x (source_eq x b)).symm.toLinearMap.rTensor (W.obj ⟨x⟩)) ≫
      convolutionι V W a x g ((source_eq x b).trans p)

/-- On a single homogeneous tensor the crossing reads only the degree of the second vector. -/
theorem crossing_pure {a x b g : G} (t : a*x = x*b) (p : a*x = g)
    (v : V.obj ⟨a⟩) (w : W.obj ⟨x⟩) : (r.crossing W).app ⟨g⟩ (pureTensor V W p v w) =
      pureTensor W V (t.symm.trans p) w (r.transport x t v) := by
  obtain rfl : b = rightConjugation x a := mul_left_cancel (t.symm.trans (target_eq a x))
  change convolutionDesc V W _ (pureTensor V W p v w) = _
  rw [desc_pure]
  rfl

/-- On w_x ⊗ v_b, the inverse crossing uses the inverse linear isomorphism r_x⁻¹. -/
theorem uncrossing_pure {a x b g : G} (t : a*x = x*b) (p : x*b = g)
    (w : W.obj ⟨x⟩) (v : V.obj ⟨b⟩) : (r.uncrossing W).app ⟨g⟩ (pureTensor W V p w v) =
      pureTensor V W (t.trans p) ((r.transport x t).symm v) w := by
  obtain rfl : a = MulAut.conj x b := mul_right_cancel (t.trans (source_eq x b).symm)
  change convolutionDesc W V _ (pureTensor W V p w v) = _
  rw [desc_pure]
  rfl

/-- The two crossings are inverse isomorphisms on the full convolution vector spaces. -/
def crossingIso : V ⊗ W ≅ W ⊗ V where
  hom := r.crossing W
  inv := r.uncrossing W
  hom_inv_id := by
    apply homogeneousTensor_ext
    intro a x v w
    simp only [NatTrans.comp_app,ModuleCat.comp_apply,NatTrans.id_app,ModuleCat.id_apply]
    rw [crossing_pure r W (target_eq a x),uncrossing_pure r W (target_eq a x),LinearEquiv.symm_apply_apply]
  inv_hom_id := by
    apply homogeneousTensor_ext
    intro x b w v
    simp only [NatTrans.comp_app,ModuleCat.comp_apply,NatTrans.id_app,ModuleCat.id_apply]
    rw [uncrossing_pure r W (source_eq x b),crossing_pure r W (source_eq x b),LinearEquiv.apply_symm_apply]

/-- A graded linear map on the second argument commutes with all crossings. -/
theorem crossing_natural {Y Z : Discrete G ⥤ ModuleCat.{u} k} (f : Y ⟶ Z) :
    (V ◁ f) ≫ r.crossing Z = r.crossing Y ≫ (f ▷ V) := by
  apply homogeneousTensor_ext
  intro a x v w
  simp only [NatTrans.comp_app,ModuleCat.comp_apply,whiskerLeft_pureTensor,
    r.crossing_pure _ (target_eq a x),whiskerRight_pureTensor]

/-- Replacing the intermediate label of a triple pure tensor by the product of its two degrees. -/
theorem flatten_degree (Y Z V : Discrete G ⥤ ModuleCat.{u} k)
    {x y c bc g : G} (p : y*c = bc) (q : x*bc = g)
    (w : Y.obj ⟨x⟩) (z : Z.obj ⟨y⟩) (v : V.obj ⟨c⟩) :
    pureTensor Y (Z ⊗ V) q w (pureTensor Z V p z v) =
      pureTensor Y (Z ⊗ V) ((congrArg (x*·) p).trans q) w (pureTensor Z V rfl z v) := by
  subst bc
  rfl

/-- The half-braiding hexagon on three graded diagrams is precisely
r_y r_x = θ_a(x,y) r_{xy} on their homogeneous vectors. -/
theorem crossing_hexagon (Y Z : Discrete G ⥤ ModuleCat.{u} k) :
    (twistAssociator ω V Y Z).hom ≫ r.crossing (Y ⊗ Z) ≫ (twistAssociator ω Y Z V).hom =
    (r.crossing Y ▷ Z) ≫ (twistAssociator ω Y V Z).hom ≫ (Y ◁ r.crossing Z) := by
  apply leftTriple_ext
  intro a x y v w z
  dsimp only
  let b := rightConjugation x a
  let c := rightConjugation (x*y) a
  have p : a*x = x*b := target_eq a x
  have q : b*y = y*c := by simp [c,b,mul_assoc]
  have t : a*(x*y) = (x*y)*c := target_eq a (x*y)
  simp only [NatTrans.comp_app,ModuleCat.comp_apply,whiskerRight_pureTensor,
    twistAssociator_hom_pureTensor, map_smul, r.crossing_pure _ t, r.crossing_pure _ p,
    whiskerLeft_pureTensor, r.crossing_pure _ q, r.comp x y p q v,
    pureTensor_smul_right,smul_smul]
  congr 1
  · exact congrArg Units.val (show ω a x y * ω x y c = ω x b y * doubleTheta ω a x y by
      unfold doubleTheta
      rw [mul_comm (ω x b y), div_mul_cancel])
  · exact (flatten_degree ..).symm

variable (h : IsAssociatorCocycle ω) {X : TwistedGradedVec ω h}

/-- A finite graded space with a projective conjugation action defines an object of
Z(Vec_G^ω), with half-braiding v_a ⊗ w_x ↦ w_x ⊗ r_x(v_a). -/
def centerObject (rX : ConjugationAction ω X.obj) : Center (TwistedGradedVec ω h) :=
  ⟨X, {
    β := fun Y => ObjectProperty.isoMk (IsFinite k G) (rX.crossingIso Y.obj)
    naturality := fun f => ObjectProperty.hom_ext _ (rX.crossing_natural f.hom)
    monoidal := by
      intro Y Z
      apply (cancel_epi (α_ X Y Z).hom).mp
      apply (cancel_mono (α_ Y Z X).hom).mp
      simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Iso.hom_inv_id_assoc]
      exact ObjectProperty.hom_ext _ (rX.crossing_hexagon Y.obj Z.obj) }⟩

end ConjugationAction
end CatLib.GradedVec
