/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:13:32 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.SubgroupTransport
public import CatLib.FusionCategory.Center.TranslationMaps
public import CatLib.Models.GradedVec.Twist.TwinCharacterHom

/-! # Subgroup intertwiners and maps out of the Morita image -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator.SubgroupMaps
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec TwistedGradedVec.SubgroupDatum
open scoped Classical
open FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
universe u
variable {G k : Type u} [Group G] [Field k] [Finite G] {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} {P : SubgroupDatum h} (X : Center (TwistedGradedVec ω h)) (M : Bimod P.alg P.alg)

attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
/-- The space of degree-preserving families `∏ a, Hom(X_a,Y_a)`. -/
abbrev Maps := (a : G) → X.1.obj.obj ⟨a⟩ →ₗ[k] M.X.obj.obj ⟨a⟩

/-- The diagonal action `(x ⋅ f)_a = T_{M,x}⁻¹ ∘ f_{x⁻¹ax} ∘ r_{X,x}`. -/
def act (x : P.H) : Module.End k (Maps X M) where
  toFun f a := (transport M x (ConjugationAction.target_eq a x.val)).symm.toLinearMap ∘ₗ
    f (rightConjugation x.val a) ∘ₗ (centralTransport X x.val (ConjugationAction.target_eq a x.val)).toLinearMap
  map_add' f g := by
    funext a
    apply LinearMap.ext
    intro v
    simp
  map_smul' c f := by
    funext a
    apply LinearMap.ext
    intro v
    exact map_smul (transport M x (ConjugationAction.target_eq a x.val)).symm c _

theorem act_apply (f : Maps X M) {a b : G} (x : P.H) (p : a*x.val=x.val*b)
    (v : X.1.obj.obj ⟨a⟩) :
    transport M x p (act X M x f a v) = f b (centralTransport X x.val p v) := by
  have e := rightConjugation_target p
  subst b
  exact (transport M x _).apply_symm_apply _

/-- The factors `θ_a(x,y)` in the source and target cancel. -/
theorem act_mul (x y : P.H) (f : Maps X M) :
    act X M x (act X M y f) = act X M (x*y) f := by
  funext a
  apply LinearMap.ext
  intro v
  let p := ConjugationAction.target_eq a x.val
  let q := ConjugationAction.target_eq (rightConjugation x.val a) y
  have t : a*(x.val*y.val) = (x.val*y.val)*rightConjugation y.val (rightConjugation x.val a) := by
    rw [← rightConjugation_mul_apply]
    exact ConjugationAction.target_eq _ _
  apply (transport M x p).injective
  apply (transport M y q).injective
  rw [act_apply, act_apply, centralTransport_comp X x.val y.val p q v t, map_smul,
      transport_comp M x y p q _ t, act_apply]
  rfl

def graded : (X.1 ⟶ M.X) →ₗ[k] Maps X M where
  toFun f a := (f.hom.app ⟨a⟩).hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evaluate (f : X.1 ⟶ M.X) {a b : G} (x : P.H) (p : a*x.val=x.val*b)
    (v : X.1.obj.obj ⟨a⟩) :
    let w := pureTensor X.1.obj P.alg.X.obj rfl v (P.basis x)
    (f ▷ P.alg.X ≫ M.actRight).hom.app ⟨a*x.val⟩ w =
      ((X.2.β P.alg.X).hom ≫ P.alg.X ◁ f ≫ M.actLeft).hom.app ⟨a*x.val⟩ w ↔
    transport M x p (graded X M f a v) = graded X M f b (centralTransport X x p v) := by
  intro w
  change M.actRight.hom.app _ ((f.hom ▷ P.alg.X.obj).app _ w) =
    M.actLeft.hom.app _ ((P.alg.X.obj ◁ f.hom).app _ ((X.2.β P.alg.X).hom.hom.app _ w)) ↔ _
  unfold w
  erw [whiskerRight_pureTensor,centralTransport_pure X P.alg.X p,whiskerLeft_pureTensor,
    ← (left_injective M x p.symm).eq_iff]
  change _ ↔ left M x p.symm (transport M x p _) = _
  rw [left_transport]
  rfl

theorem central_iff (f : X.1 ⟶ M.X) : translation.Central k X M f ↔
    ∀ x, act X M x (graded X M f) = graded X M f := by
  constructor
  · intro hf x
    funext a
    apply LinearMap.ext
    intro v
    let p := ConjugationAction.target_eq a x.val
    apply (transport M x p).injective
    rw [act_apply]
    exact ((evaluate X M f x p v).mp (by rw [show f ▷ _ ≫ _ = _ from hf])).symm
  · intro hf
    apply ObjectProperty.hom_ext (IsFinite k G)
    apply homogeneousTensor_ext X.1.obj P.alg.X.obj
    intro a x v w
    by_cases hx : x ∈ P.H
    · let y : P.H := ⟨x,hx⟩
      let p := ConjugationAction.target_eq a x
      have e := act_apply X M (graded X M f) y p v
      rw [hf] at e
      have u := (evaluate X M f y p v).mpr e
      have hw : w = w ⟨hx⟩ • P.basis y := SubgroupAlgebra.eq_smul_basisVector P.H (Set.toFinite _) y w
      rw [hw,pureTensor_smul_right,map_smul,map_smul]
      exact congrArg (w ⟨hx⟩ • ·) u
    · have hw : w = 0 := SubgroupAlgebra.off_zero P.H (Set.toFinite _) hx w
      rw [hw,pureTensor_zero_right,map_zero,map_zero]

end CatLib.GroupIndicator.SubgroupMaps
