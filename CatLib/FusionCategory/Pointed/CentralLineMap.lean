/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:20:34 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ModuleBicharacter
public import CatLib.TensorCategory.Module.FullCenterDual

/-! # When a central line maps to a twisted subgroup algebra -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum
open CategoryTheory MonoidalCategory GradedVec GradedVec.SubgroupAlgebra
open scoped Classical MonObj
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} (P : SubgroupDatum h) (Z : CentralLine h)
local instance : MonoidalCategoryStruct (Discrete G ⥤ ModuleCat k) :=
  (diagramConvolution k G).toMonoidalCategoryStruct
local notation "A" => P.alg.X
local notation "m" => multiplication P.H (Set.toFinite _) P.ψ

private theorem test (f : Z.obj.1 ⟶ (A)) (hz : Z.z ∈ P.H) (y : P.H)
    (v : Z.obj.1.obj.obj ⟨Z.z⟩) (w : (A).obj.obj ⟨y.val⟩)
    (i : PLift (Z.z * y.val ∈ P.H)) :
    let t := pureTensor Z.obj.1.obj (A).obj rfl v w
    (f ▷ (A) ≫ μ[(A)]).hom.app ⟨Z.z*y.val⟩ t i =
      ((Z.obj.2.β (A)).hom ≫ (A) ◁ f ≫ μ[(A)]).hom.app ⟨Z.z*y.val⟩ t i ↔
    (P.ψ ⟨Z.z,hz⟩ y : k) * f.hom.app ⟨Z.z⟩ v ⟨hz⟩ * w ⟨y.property⟩ =
      (Z.c y : k) * ((P.ψ y ⟨Z.z,hz⟩ : k) * w ⟨y.property⟩ * f.hom.app ⟨Z.z⟩ v ⟨hz⟩) := by
  intro t
  change (m).app ⟨Z.z*y.val⟩ ((f.hom ▷ (A).obj).app ⟨Z.z*y.val⟩ t) i =
    (m).app ⟨Z.z*y.val⟩ (((A).obj ◁ f.hom).app ⟨Z.z*y.val⟩ ((Z.obj.2.β (A)).hom.hom.app ⟨Z.z*y.val⟩ t)) i ↔ _
  unfold t
  rw [whiskerRight_pureTensor,centralTransport_pure Z.obj (A) (Z.central y) rfl,
    Z.acts,pureTensor_smul_right,map_smul,whiskerLeft_pureTensor,map_smul]
  erw [
    multiplication_apply P.H (Set.toFinite _) P.ψ hz y.property]
  change _ = (Z.c y : k) * ((m).app ⟨Z.z*y.val⟩ _ i) ↔ _
  erw [multiplication_apply P.H (Set.toFinite _) P.ψ y.property hz]

theorem centralMap_iff (f : Z.obj.1 ⟶ (A)) (hf : f ≠ 0) :
    IsCentralMap (A) Z.obj f ↔ Z.z ∈ P.H ∧ ∀ y ∈ P.H, P.pairing Z.z y = Z.c y := by
  let v := lineVector (k := k) Z.z
  have ne : f.hom.app ⟨Z.z⟩ v ≠ 0 := fun e => hf ((fromLineEquiv (A) Z.z).injective e)
  constructor
  · intro h
    have hz : Z.z ∈ P.H := by
      by_contra e
      exact ne (off_zero P.H (Set.toFinite _) e _)
    refine ⟨hz,fun y hy => ?_⟩
    let b : P.H := ⟨y,hy⟩
    have u := (P.test Z f hz b v (P.basis b) ⟨P.H.mul_mem hz hy⟩).mp
      (congrArg (fun g : Z.obj.1 ⊗ (A) ⟶ (A) => g.hom.app ⟨Z.z*y⟩
        (pureTensor Z.obj.1.obj (A).obj rfl v (P.basis b)) ⟨P.H.mul_mem hz hy⟩) h)
    have nv : f.hom.app ⟨Z.z⟩ v ⟨hz⟩ ≠ 0 := fun t => ne (funext fun _ => t)
    rw [pairing_mem _ hz hy,div_eq_iff_eq_mul]
    change (P.ψ ⟨Z.z,hz⟩ b : k) * f.hom.app ⟨Z.z⟩ v ⟨hz⟩ * 1 =
      (Z.c y : k) * ((P.ψ b ⟨Z.z,hz⟩ : k) * 1 * f.hom.app ⟨Z.z⟩ v ⟨hz⟩) at u
    rw [mul_one,mul_one,← mul_assoc] at u
    exact Units.ext (mul_right_cancel₀ nv u)
  · rintro ⟨hz,r⟩
    apply ObjectProperty.hom_ext
    apply homogeneousTensor_ext Z.obj.1.obj (A).obj
    intro x y a b
    by_cases hx : Z.z = x
    · subst x
      by_cases hy : y ∈ P.H
      · funext i
        apply (P.test Z f hz ⟨y,hy⟩ a b i).mpr
        have e := r y hy
        rw [P.pairing_mem hz hy,div_eq_iff_eq_mul] at e
        rw [e,Units.val_mul]
        ac_rfl
      · rw [off_zero P.H (Set.toFinite _) hy b]
        simp
    · rw [(line_off k hx).elim a 0]
      simp

theorem centralMap_nontrivial_iff :
    Nontrivial {f : Z.obj.1 ⟶ (A) // IsCentralMap (A) Z.obj f} ↔
      Z.z ∈ P.H ∧ ∀ y ∈ P.H, P.pairing Z.z y = Z.c y := by
  let z : {f : Z.obj.1 ⟶ (A) // IsCentralMap (A) Z.obj f} := ⟨0,by simp [IsCentralMap]⟩
  constructor
  · intro nt
    obtain ⟨f,hf⟩ := exists_ne z
    exact (P.centralMap_iff Z f.val (fun h => hf (Subtype.ext h))).mp f.property
  · intro s
    let x : P.H := ⟨Z.z,s.1⟩
    let f : Z.obj.1 ⟶ (A) := basisInclusion P.H (Set.toFinite _) x
    have h : f ≠ 0 := basisInclusion_ne_zero P.H (Set.toFinite _) x
    exact ⟨⟨f,(P.centralMap_iff Z f h).mpr s⟩,z,fun e => h (congrArg Subtype.val e)⟩

end CatLib.TwistedGradedVec.SubgroupDatum
