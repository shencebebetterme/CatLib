/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:52:07 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.PointStabilizer
public import CatLib.Models.GradedVec.Twist.EtaleAlgebra

/-! # The orbit map of a graded point

To v ∈ L_a associate the section x ↦ χ_{x⁻¹ax}(r_x v). Evaluating at xt
for t ∈ H gives the prescribed transition function. The resulting map
L → A(H,F,γ,ε) is a morphism of algebras in the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.GradedPoint
open CategoryTheory MonoidalCategory GradedVec
open scoped MonObj Classical
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {L : Center (TwistedGradedVec ω h)} [MonObj L]
  (B : GradedPoint L) (n : IsNormalizedAssociator ω) {a b : G}
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local notation "r" => centralTransport L
local notation "c" => rightConjugation
local notation "θ" => doubleTheta ω
local notation "Γ" => conjugationCochain ω
local notation "Vₗ" => ObjectProperty.FullSubcategory.obj (Sigma.fst L)

/-- Evaluate v_a at the translate x of the chosen graded point. -/
def atFrame (a x : G) : fiber L a →ₗ[k] k :=
  (B.eval _).comp (r x (ConjugationAction.target_eq a x)).toLinearMap

theorem atFrame_eq {x : G} (p : a*x=x*b) (v : fiber L a) :
    B.atFrame a x v = B.eval b (r x p v) := by
  have e := rightConjugation_target p
  subst b
  rfl

/-- The projective translation law holds before imposing any support condition. -/
theorem atFrame_transport (x y : G) (p : a*x=x*b) (v : fiber L a) :
    B.atFrame b y (r x p v) = (θ a x y : k) * B.atFrame a (x*y) v := by
  have q := ConjugationAction.target_eq b y
  have t : a*(x*y)=(x*y)*c y b := by rw [← mul_assoc,p,mul_assoc,q,mul_assoc]
  rw [B.atFrame_eq q,B.atFrame_eq t,centralTransport_comp L x y p q v t,
    map_smul,smul_eq_mul]

variable [Finite G] [IsCommMonObj L]
local notation "P" => B.datum n

theorem zero_of_inactive {x : G} (ha : ¬ (P).active a x) (v : fiber L a) :
    B.atFrame a x v = 0 := by
  by_contra ne
  exact ha (show c x a ∈ B.support from ⟨r x (ConjugationAction.target_eq a x) v,ne⟩)

theorem atFrame_transition (v : fiber L a) (x t : G) (ht : t ∈ (P).H) :
    B.atFrame a (x*t) v = ((P).transition a x t : k) * B.atFrame a x v := by
  by_cases ha : (P).active a x
  · have e := B.atFrame_transport x t (ConjugationAction.target_eq a x) v
    have q := ConjugationAction.target_eq (c x a) t
    rw [B.atFrame_eq q,B.eval_transport n ⟨t,ht⟩ ⟨c x a,ha⟩ q] at e
    rw [TwistedEtaleDatum.transition,(P).transportCoeff_of_mem ht ha,Units.val_div_eq_div_val]
    apply mul_left_cancel₀ (θ a x t).ne_zero
    rw [← e,← mul_assoc,mul_div_cancel₀ _ (θ a x t).ne_zero]
    rfl
  · rw [B.zero_of_inactive n ha,B.zero_of_inactive n (mt ((P).active_mul_iff a x ht).mp ha),
      mul_zero]

/-- The orbit map L_a → A_a takes v to the section x ↦ χ(r_x v). -/
def sectionMap (a : G) : fiber L a →ₗ[k] (P).transferFiber a where
  toFun v := ⟨fun x => B.atFrame a x v,fun _ ha => B.zero_of_inactive n ha v,
    B.atFrame_transition n v⟩
  map_add' v w := Subtype.ext (funext fun x => (B.atFrame a x).map_add v w)
  map_smul' s v := Subtype.ext (funext fun x => (B.atFrame a x).map_smul s v)

theorem sectionMap_unit : B.sectionMap n 1 (unitElement L) = (P).unitSection n := by
  apply Subtype.ext
  funext x
  have p : 1*x=x*1 := by simp
  have e := map_centralTransport η[L] x p (unitVector (k := k) (rfl : (1 : G) = 1))
  erw [centralTransport_unit n] at e
  change unitElement L = r x p (unitElement L) at e
  change B.atFrame 1 x (unitElement L) = (↑(B.weight 1 1)⁻¹ : k)
  rw [B.atFrame_eq p,← e,B.unit]

theorem sectionMap_mul {d : G} (pab : a*b=d) (v : fiber L a) (w : fiber L b) :
    B.sectionMap n d (gradedMul L pab v w) =
      (P).sectionProduct h pab (B.sectionMap n a v) (B.sectionMap n b w) := by
  subst d
  apply Subtype.ext
  funext x
  change B.atFrame (a*b) x (gradedMul L rfl v w) =
    ((P).blockProduct a b x : k) * B.atFrame a x v * B.atFrame b x w
  have p := ConjugationAction.target_eq a x
  have q := ConjugationAction.target_eq b x
  have t : (a*b)*x=x*(c x a*c x b) := by rw [mul_assoc,q,← mul_assoc,p,mul_assoc]
  rw [B.atFrame_eq t,transport_gradedMul L x p q t rfl rfl,map_smul,smul_eq_mul,
    B.mul,← B.atFrame_eq p,← B.atFrame_eq q]
  by_cases ha : (P).active a x
  · by_cases hb : (P).active b x
    · rw [TwistedEtaleDatum.blockProduct,(P).mulCoeff_of_mem ha hb,Units.val_mul,
        mul_assoc,mul_assoc,mul_assoc]
      rfl
    · simp [B.zero_of_inactive n hb w]
  · simp [B.zero_of_inactive n ha v]

variable [Fintype G]

/-- The orbit map as a morphism in Z(Vec_G^ω). -/
def orbitMap : L ⟶ (P).centerObject h n :=
  homOfTransport (ObjectProperty.homMk (Discrete.natTrans fun ⟨a⟩ =>
    ModuleCat.ofHom (B.sectionMap n a))) (by
    intro a b x p v
    change B.sectionMap n b (r x p v) = centralTransport ((P).centerObject h n) x p
      (B.sectionMap n a v)
    rw [TwistedEtaleDatum.centerObject_transport]
    exact Subtype.ext (funext fun y => B.atFrame_transport x y p v))

/-- Both unit and multiplication are preserved by the central orbit map. -/
instance orbitMap_isMonHom :
    IsMonHom (show L ⟶ ((P).algebra h n).X from B.orbitMap n) where
  one_hom := by
    apply fromUnit_ext
    exact (B.sectionMap_unit n).trans ((P).unitMap_one n).symm
  mul_hom := by
    apply Center.ext
    apply ObjectProperty.hom_ext (IsFinite k G)
    let F : Vₗ ⟶ (P).diagram := (B.orbitMap n).f.hom
    change μ[L].f.hom ≫ F = (F ⊗ₘ F) ≫ (P).multiplication h
    apply homogeneousTensor_ext Vₗ Vₗ
    intro a b v w
    change F.app _ (gradedMul L rfl v w) = ((P).multiplication h).app ⟨a*b⟩
      ((F ⊗ₘ F).app _ (pureTensor Vₗ Vₗ rfl v w))
    erw [tensorHom_pureTensor,TwistedEtaleDatum.multiplication_apply]
    exact B.sectionMap_mul n rfl v w

end CatLib.TwistedGradedVec.GradedPoint
