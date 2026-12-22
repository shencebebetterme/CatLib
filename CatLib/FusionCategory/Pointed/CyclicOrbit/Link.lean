/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:27:30 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Spectrum
public import CatLib.FusionCategory.Pointed.CyclicOrbit.Complement

/-! # Double braiding with a representation in the untwisted center -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec SubgroupDatum
open scoped Classical TensorProduct
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {G k : Type} [Group G] [Field k]
local notation "V" => Untwisted k G
local notation "Z" => Center (Untwisted k G)
local notation "h₀" => trivialTwist k G

def returnMap (X : Z) (a : G) : Module.End k (X.1.obj.obj ⟨1⟩) :=
  (centralTransport X a (show 1*a=a*1 by simp)).toLinearMap

def Weight (X : Z) (a : G) (t : k) : Prop :=
  ∃ x, x ≠ 0 ∧ returnMap X a x = t • x

variable {X Y : Center (Untwisted k G)} {a : G} {t : k}
local notation "U" => ObjectProperty.FullSubcategory.obj (Sigma.fst X)
local notation "W" => ObjectProperty.FullSubcategory.obj (Sigma.fst Y)

theorem link_pure (X Y : Z) {a g : G} (e : 1*a=g) (x : X.1.obj.obj ⟨1⟩) (y : Y.1.obj.obj ⟨a⟩) :
    monodromyFiber X Y g (pureTensor X.1.obj Y.1.obj e x y) =
      pureTensor X.1.obj Y.1.obj e (returnMap X a x) y := by
  have h : 1*a=a*1 := by simp
  rw [monodromy_pure X Y e h h.symm]
  have l : centralTransport Y 1 h.symm y = y :=
    (conjugationAction Y).transport_one (trivial_normalized (𝕜 := k) G) a y
  rw [l]
  rfl

theorem Weight.link (h : Weight X a t) (f : HasFlux Y a) : LinkEigen t X Y := by
  obtain ⟨x,nx,e⟩ := h
  obtain ⟨y,ny⟩ := exists_ne (0 : (W).obj ⟨a⟩)
  intro iso
  let d := (doubleBraiding X Y).hom - t • 𝟙 _
  let F := Center.forget (V) ⋙ eval k a
  have hi : IsIso (F.map d) := F.map_isIso d
  have inj := (ConcreteCategory.isIso_iff_bijective (F.map d)).mp hi |>.1
  have z : pureTensor U W (one_mul a) x y = 0 := by
    apply inj
    rw [map_zero]
    change monodromyFiber X Y a (pureTensor U W _ x y) - t • pureTensor U W (one_mul a) x y = 0
    rw [link_pure,e,pureTensor_smul_left,sub_self]
  exact tmul_ne_zero_of_ne_zero k nx ny (convolutionι_injective U W (one_mul a)
    (z.trans (map_zero _).symm))

theorem weight_of_link (h : LinkEigen t X Y) (rep : ∀ a, HasFlux X a → a = 1) :
    ∃ a, HasFlux Y a ∧ Weight X a t := by
  by_contra! bad
  apply h
  rw [← isIso_iff_of_reflects_iso _ (Center.forget (V)),← isIso_iff_of_reflects_iso _ (IsFinite k G).ι]
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  rintro ⟨g⟩
  let F := Center.forget (V) ⋙ eval k g
  let d := (doubleBraiding X Y).hom - t • 𝟙 _
  apply (ConcreteCategory.isIso_iff_bijective (F.map d)).mpr
  let : FiniteDimensional k (F.obj (X ⊗ Y)) := (X ⊗ Y).1.property.2 g
  suffices Function.Surjective (F.map d).hom from
    ⟨(LinearMap.injective_iff_surjective).mpr this,this⟩
  intro z
  apply convolution_induction U W g (fun w => ∃ v, (F.map d).hom v = w)
    ⟨0,map_zero _⟩ _ _ z
  · rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u+v,map_add _ _ _⟩
  intro a b p x y
  by_cases nx : x = 0
  · exact ⟨0,by rw [map_zero,nx,pureTensor_zero_left]⟩
  by_cases ny : y = 0
  · exact ⟨0,by rw [map_zero,ny,pureTensor_zero_right]⟩
  obtain rfl := rep a ⟨x,0,nx⟩
  let : FiniteDimensional k ((U).obj ⟨1⟩) := X.1.property.2 1
  let l := returnMap X b - t • LinearMap.id
  have inj : Function.Injective l := by
    apply (injective_iff_map_eq_zero l).mpr
    intro w hw
    exact Classical.byContradiction fun ne => bad b ⟨y,0,ny⟩ ⟨w,ne,sub_eq_zero.mp hw⟩
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp inj x
  refine ⟨pureTensor U W p v y,?_⟩
  change monodromyFiber X Y g (pureTensor U W p v y) - t • pureTensor U W p v y =
    pureTensor U W p x y
  change returnMap X b v - t • v = x at hv
  rw [link_pure,← hv,sub_eq_add_neg,sub_eq_add_neg,pureTensor_add_left,← neg_smul,← neg_smul,
    pureTensor_smul_left]

end CatLib.TwistedGradedVec