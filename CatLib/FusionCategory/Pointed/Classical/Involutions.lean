/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:12:26 +08:00
-/
module

public import CatLib.Models.GradedVec.Total.Shift
public import CatLib.FusionCategory.Pointed.CyclicOrbit.Complement

/-! # Involutory tensor automorphisms on diagonal subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.Total
open CategoryTheory MonoidalCategory Pushforward
open scoped TensorProduct Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {k G : Type} [Field k] [Group G]
local notation "V" I => TwistedGradedVec (fun _ _ _ : I => (1 : kˣ)) (TwistedGradedVec.SubgroupDatum.trivialTwist k I)
local notation "D" I => Discrete I ⥤ ModuleCat k
local instance (Γ : Type) [Group Γ] : MonoidalCategoryStruct (D Γ) :=
  (diagramConvolution k Γ).toMonoidalCategoryStruct

open TwistedGradedVec SubgroupDatum Functor.LaxMonoidal
local notation "f₀" => (1 : G →* Unit)
local notation "w" => (fun _ _ _ : Unit => (1 : kˣ))
local notation "U" => Untwisted k G
local notation "C" => Center (Untwisted k G)
open ConjugationAction
local notation "A" => fiber k G
local notation "h₀" => trivialTwist k G

open DoubleTriple
open scoped IsMulCommutative
variable (H : Subgroup G) [H.Normal] [IsMulCommutative H]
local notation "P" => diagonal kˣ H
local notation "n₀" => trivial_normalized (𝕜 := k) G

theorem returns {X : C} (h : (P).objects (h₀) X) {a b : G}
    (ha : HasFlux X a) (hb : b ∈ H) :
    ∃ p : a*b=b*a, ∀ x, centralTransport X b p x = x := by
  obtain ⟨ha',e⟩ := h a ha
  refine ⟨(P).commute ha' hb,fun x => ?_⟩
  exact (e b hb x).trans (one_smul _ x)

theorem flip {X Y : C} (h : (P).objects (h₀) X) (t : (P).objects (h₀) Y) :
    μ (A) X Y ≫ (A).map (β_ X Y).hom =
      (β_ ((A).obj X) ((A).obj Y)).hom ≫ μ (A) Y X := by
  apply ext₂
  intro a b x y
  rcases subsingleton_or_nontrivial (X.1.obj.obj ⟨a⟩) with z|ha
  · rw [Subsingleton.elim x 0,map_zero,TensorProduct.zero_tmul,map_zero,map_zero]
  rcases subsingleton_or_nontrivial (Y.1.obj.obj ⟨b⟩) with z|hb
  · rw [Subsingleton.elim y 0,map_zero,TensorProduct.tmul_zero,map_zero,map_zero]
  obtain ⟨p,r⟩ := returns H h ha (t b hb).choose
  rw [ModuleCat.comp_apply,tensor_inc _ _ rfl,map_inc,ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply,tensor_inc _ _ p.symm]
  exact congrArg (inc (Y ⊗ X) (a*b)) ((centralTransport_pure X Y.1 p rfl x y).trans (by rw [r]))

theorem square {X : C} (h : (P).objects (h₀) X) {g : G} (gg : g*g ∈ H) {χ : G → kˣ}
    (v : ∀ a ∈ H, χ a * χ (rightConjugation g a) = 1) :
    (shift g χ).app X ≫ (shift g χ).app X = 𝟙 _ := by
  apply ext
  intro a x
  rcases subsingleton_or_nontrivial (X.1.obj.obj ⟨a⟩) with z|ha
  · rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero]
  obtain ⟨p,r⟩ := returns H h ha gg
  have t : rightConjugation g a * g = g*a := by
    apply mul_left_cancel (a := g)
    rw [← mul_assoc,← target_eq a g,mul_assoc,p,mul_assoc]
  rw [ModuleCat.comp_apply,shift_inc g χ X (target_eq a g),map_smul,
    shift_inc g χ X t,centralTransport_comp X g g _ _ _ p,smul_smul,← Units.val_mul,
    v a (h a ha).choose,r]
  simp only [doubleTheta,one_mul,div_one,Units.val_one,one_smul,ModuleCat.id_apply]

variable [Fintype G]
local notation "R" => DoubleTriple.regularObject (P) (h₀) (n₀)

theorem separate_cosets {g t : G} {χ ψ : G → kˣ} (hc : χ 1 = 1) (hp : ψ 1 = 1)
    (e : (shift g χ).app (R) ≫ (shift t ψ).app (R) = 𝟙 _) : g*t ∈ H := by
  apply (P).mem_of_regular_scalar (h₀) (n₀) (t := 1) (p := show 1*(g*t)=(g*t)*1 by simp)
  intro x
  apply inc_injective (R) 1
  have u := congr($e (inc (R) 1 x))
  rw [ModuleCat.comp_apply,shift_inc g χ _ (show 1*g=g*1 by simp),hc,Units.val_one,one_smul,
    shift_inc t ψ _ (show 1*t=t*1 by simp),hp,Units.val_one,one_smul,
    centralTransport_comp _ g t _ _ _ (show 1*(g*t)=(g*t)*1 by simp),ModuleCat.id_apply] at u
  simpa only [doubleTheta,one_mul,div_one,Units.val_one,one_smul] using u

theorem separate_weights {g : G} {χ ψ : G → kˣ}
    (e : (shift g χ).app (R) = (shift g ψ).app (R)) (a : G) (ha : a ∈ H) : χ a = ψ a := by
  have := ((P).regular_support (h₀) (n₀) a).mpr ha
  obtain ⟨x,nx⟩ := exists_ne (0 : (R).1.obj.obj ⟨a⟩)
  have u := congr($e (inc (R) a x))
  rw [shift_inc g χ _ (target_eq a g),shift_inc g ψ _ (target_eq a g)] at u
  apply Units.ext
  refine smul_left_injective k ?_ u
  rw [map_ne_zero_iff _ (inc_injective (R) _),map_ne_zero_iff _ (centralTransport _ _ _).injective]
  exact nx

end CatLib.GradedVec.Total