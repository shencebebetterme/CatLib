/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:39:37 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ScalarAutoequivalence
public import CatLib.Models.GradedVec.Twist.DoubleCentralizes
public import CatLib.CategoryTheory.Monoidal.CenterPseudofunctor

/-! # The effect of induction on the conjugation action -/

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
open FusionCenter
local notation "F" => scalarAuto p j
local notation "E" => mapEquivalence (scalarAuto p j)

theorem induced_crossing (X : Z) (Y : V) :
    (((E).obj X).2.β ((F).obj Y)).hom ≫ μ (F) Y X.1 =
      μ (F) X.1 Y ≫ (F).map (X.2.β Y).hom := by
  rw [mapEquivalence_crossing,Category.assoc,Category.assoc,Functor.Monoidal.δ_μ,
    Category.comp_id]

/-- The scalar contribution of the tensorator to the transported
half-braiding is the quotient of the input and output tensorators. -/
theorem induced_transport (X : Z) {a b x : G} (e : a*x=x*b)
    (v : X.1.obj.obj ⟨p a⟩) :
    centralTransport ((E).obj X) x e v =
      ((j.val a x / j.val x b : 𝕜ˣ) : 𝕜) •
        centralTransport X (a := p a) (b := p b) (p x) (by rw [← map_mul,← map_mul,e]) v := by
  let Y : V := line 𝕜 (p x)
  let w := lineVector (k := 𝕜) (p x)
  have eq := congrArg (fun f : (F).obj X.1 ⊗ (F).obj Y ⟶ (F).obj (Y ⊗ X.1) =>
    f.hom.app ⟨a*x⟩ (pureTensor _ _ rfl v w)) (induced_crossing p j X Y)
  let T := (E).obj X
  change (μ (F) Y X.1).hom.app ⟨a*x⟩ ((T.2.β ((F).obj Y)).hom.hom.app ⟨a*x⟩
      (pureTensor _ _ rfl v w)) =
    ((F).map (X.2.β Y).hom).hom.app ⟨a*x⟩ ((μ (F) X.1 Y).hom.app ⟨a*x⟩ (pureTensor _ _ rfl v w)) at eq
  have ep : p a * p x = p x * p b := by rw [← map_mul,← map_mul,e]
  erw [centralTransport_pure T ((F).obj Y) e rfl v w,
    scalarAuto_tensor p j Y X.1 e.symm w (centralTransport T x e v),
    scalarAuto_tensor p j X.1 Y rfl v w,map_smul,scalarAuto_map p j,
    centralTransport_pure X Y ep (p.map_mul a x).symm v w] at eq
  let r : p x * p b = p (a*x) := ep.symm.trans (p.map_mul a x).symm
  let s := lineLeftFiber X.1.obj r
  have d : (j.val x b : 𝕜) • centralTransport T x e v =
      (j.val a x : 𝕜) • centralTransport X (p x) ep v := by
    apply s.injective
    rw [map_smul,map_smul]
    exact eq
  rw [← inv_smul_smul₀ (j.val x b).ne_zero (centralTransport T x e v),d,smul_smul]
  rw [div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val,mul_comm]

theorem ActsBy.induce {X : Z} {a x : G} (e : a*x=x*a) {t : 𝕜ˣ}
    (h : ActsBy X (show p a * p x = p x * p a by rw [← map_mul,← map_mul,e]) t) :
    ActsBy ((E).obj X) e (j.val a x / j.val x a * t) := by
  intro v
  erw [induced_transport p j X e v,h v,smul_smul]
  rfl

end CatLib.TwistedGradedVec
