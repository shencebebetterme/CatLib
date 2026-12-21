/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:24:51 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.TwistRigidity
public import CatLib.Models.GradedVec.Twist.ConjugationTensor

/-! # The regular bundle on the conjugation groupoid -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec SubgroupDatum
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {𝕜 : Type} [Field 𝕜]
variable {G : Type} [Group G] [Fintype G]
local notation "h₀" => trivialTwist 𝕜 G
local notation "V" => Untwisted 𝕜 G
local notation "Z" => Center (Untwisted 𝕜 G)
namespace RegularTransport

def diagram (G : Type) : Discrete G ⥤ ModuleCat 𝕜 :=
  Discrete.functor fun _ => ModuleCat.of 𝕜 (G → 𝕜)

omit [Fintype G] in
def shift (x : G) : (G → 𝕜) ≃ₗ[𝕜] (G → 𝕜) where
  toFun f y := f (x*y)
  invFun f y := f (x⁻¹*y)
  left_inv f := by funext; simp
  right_inv f := by funext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def action (G : Type) [Group G] :
    ConjugationAction (fun _ _ _ : G => (1 : 𝕜ˣ)) (diagram (𝕜 := 𝕜) G) where
  transport x _ := shift x
  comp x y _ _ v := by
    simp only [doubleTheta,one_mul,div_one,Units.val_one,one_smul]
    change shift y (shift x v) = shift (x*y) v
    funext z
    exact congrArg v (mul_assoc x y z).symm

def bundle (G : Type) [Group G] [Fintype G] : Center (Untwisted 𝕜 G) :=
  let X : Untwisted 𝕜 G := ⟨diagram (𝕜 := 𝕜) G,Set.toFinite _,fun _ =>
    inferInstanceAs (Module.Finite 𝕜 (G → 𝕜))⟩
  ConjugationAction.centerObject (X := X) (trivialTwist 𝕜 G) (action (𝕜 := 𝕜) G)

local notation "R" => bundle (𝕜 := 𝕜) G

theorem transport {a b : G} (x : G) (p : a*x=x*b) (v : G → 𝕜) :
    centralTransport (R) x p v = shift x v :=
  centralTransport_centerObject (X := (R).1) (action (𝕜 := 𝕜) G) x p v

omit [Fintype G] in
def mask (t a : G) : (G → 𝕜) →ₗ[𝕜] (G → 𝕜) where
  toFun f y := if y⁻¹*a*y = t then f y else 0
  map_add' f g := by funext y; by_cases h : y⁻¹*a*y = t <;> simp [h]
  map_smul' r f := by funext y; by_cases h : y⁻¹*a*y = t <;> simp [h]

def projection (t : G) : (R) ⟶ (R) :=
  homOfTransport (ObjectProperty.homMk (Discrete.natTrans fun ⟨a⟩ =>
    ModuleCat.ofHom (mask t a))) (by
      intro a b x p v
      change mask t b (centralTransport (R) x p v) = centralTransport (R) x p (mask t a v)
      rw [transport,transport]
      funext y
      have eq : (x*y)⁻¹*a*(x*y) = y⁻¹*b*y := by
        rw [mul_inv_rev,mul_assoc,mul_assoc,← mul_assoc a,p]
        group
      simp [shift,mask,← eq])

def multiply : (R) ⊗ (R) ⟶ (R) := by
  let m : ((R) ⊗ (R)).1.obj ⟶ diagram G :=
    Discrete.natTrans fun ⟨g⟩ => convolutionDesc (g := g) (diagram (𝕜 := 𝕜) G) (diagram (𝕜 := 𝕜) G) fun _ _ _ =>
      ModuleCat.ofHom (LinearMap.mul' 𝕜 (G → 𝕜))
  have val {a b g : G} (p : a*b=g) (v w : G → 𝕜) :
      m.app ⟨g⟩ (pureTensor (diagram (𝕜 := 𝕜) G) (diagram (𝕜 := 𝕜) G) p v w) = v*w := by
    change convolutionDesc (diagram (𝕜 := 𝕜) G) (diagram (𝕜 := 𝕜) G) (fun _ _ _ =>
      ModuleCat.ofHom (LinearMap.mul' 𝕜 (G → 𝕜))) (pureTensor _ _ p v w) = _
    rw [desc_pure]
    rfl
  refine homOfTransport (ObjectProperty.homMk m) ?_
  intro a b x p v
  change m.app ⟨b⟩ (centralTransport ((R) ⊗ (R)) x p v) = centralTransport (R) x p (m.app ⟨a⟩ v)
  induction v using convolution_induction (diagram (𝕜 := 𝕜) G) (diagram (𝕜 := 𝕜) G) a with
  | zero => erw [map_zero, map_zero, map_zero, map_zero]
  | add _ _ hv hw => simp only [map_add,hv,hw]
  | pure c d t v w =>
    subst a
    have eq : b = rightConjugation x c * rightConjugation x d := by
      apply mul_left_cancel (a := x)
      rw [← p,← mul_assoc,← ConjugationAction.target_eq,mul_assoc c x,← ConjugationAction.target_eq,mul_assoc]
    subst b
    erw [centralTransport_tensor (R) (R) x (ConjugationAction.target_eq c x)
      (ConjugationAction.target_eq d x) p v w]
    simp only [conjugationCochain,one_mul,div_one,Units.val_one,one_smul]
    erw [val,val,transport,transport,transport]
    rfl

theorem multiply_apply {a b g : G} (p : a*b=g) (v w : G → 𝕜) :
    (multiply (𝕜 := 𝕜) (G := G)).f.hom.app ⟨g⟩ (pureTensor (diagram (𝕜 := 𝕜) G) (diagram (𝕜 := 𝕜) G) p v w) = v*w := by
  change convolutionDesc (diagram (𝕜 := 𝕜) G) (diagram (𝕜 := 𝕜) G) (fun _ _ _ =>
    ModuleCat.ofHom (LinearMap.mul' 𝕜 (G → 𝕜))) (pureTensor _ _ p v w) = _
  rw [desc_pure]
  rfl

end RegularTransport
end CatLib.TwistedGradedVec
