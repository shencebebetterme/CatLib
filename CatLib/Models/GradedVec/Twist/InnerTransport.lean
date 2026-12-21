/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:31:08 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ScalarAutoequivalence
public import CatLib.Models.GradedVec.Twist.ConjugationTensor

/-! # Inner conjugation after forgetting the half-braiding -/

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
variable {G : Type} [Group G]
local notation "h₀" => trivialTwist 𝕜 G
local notation "V" => Untwisted 𝕜 G
local notation "Z" => Center (Untwisted 𝕜 G)
open Functor.LaxMonoidal ScalarCocycle
variable (p q : MulAut G) (j l : scalarCocycles G 𝕜ˣ)
local notation "U" => Center.forget (Untwisted 𝕜 G)

theorem transport_product (X Y : Z) {a b c d g : G} (x : G)
    (e : c*d=g) (r : c*x=x*a) (s : d*x=x*b) (t : g*x=x*(a*b))
    (v : X.1.obj.obj ⟨c⟩) (w : Y.1.obj.obj ⟨d⟩) :
    centralTransport (X ⊗ Y) x t (pureTensor X.1.obj Y.1.obj e v w) =
      pureTensor X.1.obj Y.1.obj rfl (centralTransport X x r v) (centralTransport Y x s w) := by
  subst g
  rw [centralTransport_tensor X Y x r s t]
  simp [conjugationCochain]

/-- Transport by x identifies pullback by conjugation with the original
underlying graded object, compatibly with tensor products. -/
theorem innerTransport (x : G) :
    MonoidallyIsomorphic ((U) ⋙ scalarAuto (MulAut.conj x) 1) (U) := by
  let p := MulAut.conj x
  let F := scalarAuto (𝕜 := 𝕜) p 1
  have c (a : G) : p a * x = x * a := by simp [p,mul_assoc]
  let e : (U) ⋙ F ≅ (U) := NatIso.ofComponents
    (fun X => ObjectProperty.isoMk (IsFinite 𝕜 G) (Discrete.natIso fun ⟨a⟩ =>
      (centralTransport X x (c a)).toModuleIso)) (by
        intro X Y f
        apply ObjectProperty.hom_ext (IsFinite 𝕜 G)
        apply NatTrans.ext
        funext ⟨a⟩
        apply ModuleCat.hom_ext
        ext v
        exact (map_centralTransport f x (c a) v).symm)
  refine ⟨e,isMonoidal_of_tensor e.hom (fun X Y => ?_)⟩
  rw [comp_μ]
  change (μ F X.1 Y.1 ≫ F.map (𝟙 _)) ≫ e.hom.app (X ⊗ Y) =
    (e.hom.app X ⊗ₘ e.hom.app Y) ≫ 𝟙 _
  rw [F.map_id, Category.comp_id, Category.comp_id]
  apply ObjectProperty.hom_ext (IsFinite 𝕜 G)
  apply homogeneousTensor_ext
  intro a b v w
  change centralTransport (X ⊗ Y) x (c (a*b))
      ((μ F X.1 Y.1).hom.app ⟨a*b⟩ (pureTensor _ _ rfl v w)) =
    (e.hom.app X ⊗ₘ e.hom.app Y).hom.app ⟨a*b⟩ (pureTensor _ _ rfl v w)
  erw [scalarAuto_tensor p 1 X.1 Y.1 rfl v w, tensor_pure (e.hom.app X) (e.hom.app Y) v w,
    show ((1 : scalarCocycles G 𝕜ˣ).val a b : 𝕜) = 1 from rfl,one_smul]
  exact transport_product X Y x (p.map_mul a b).symm (c a) (c b) (c (a*b)) v w

end CatLib.TwistedGradedVec
