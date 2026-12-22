/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:08:36 +08:00
-/
module

public import CatLib.Models.GradedVec.Total.Evaluation

/-! # Forgetting the grading on the untwisted double -/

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

variable (k G) in
abbrev fiber : Center (Untwisted k G) ⥤ ModuleCat k :=
  Center.forget (U) ⋙ twisted (f₀) w (trivialTwist k Unit) ⋙ forgetUnit k

local notation "A" => fiber k G

abbrev inc (X : C) (a : G) : X.1.obj.obj ⟨a⟩ ⟶ (A).obj X :=
  inj (f₀) X.1.obj rfl

theorem inc_injective (X : C) (a : G) : Function.Injective (inc X a) := by
  let p (b : G) (_ : (f₀) b = 1) : X.1.obj.obj ⟨b⟩ ⟶ X.1.obj.obj ⟨a⟩ :=
    if h : b = a then eqToHom (by rw [h]) else 0
  have e (x : X.1.obj.obj ⟨a⟩) : desc (f₀) X.1.obj p (inc X a x) = x := by
    refine (desc_inj (f₀) X.1.obj p rfl x).trans ?_
    simp [p]
  exact Function.LeftInverse.injective (g := fun v => desc (f₀) X.1.obj p v) e

theorem ext {X : C} {Y : ModuleCat k} {p q : (A).obj X ⟶ Y}
    (h : ∀ a x, p (inc X a x) = q (inc X a x)) : p = q := by
  apply (pieces X.1.obj).mapObj_ext (f₀) (j := 1)
  intro a _
  exact ModuleCat.hom_ext (LinearMap.ext (h a))

theorem ext₂ {X Y : C} {Z : ModuleCat k} {p q : (A).obj X ⊗ (A).obj Y ⟶ Z}
    (h : ∀ a b x y, p (inc X a x ⊗ₜ[k] inc Y b y) = q (inc X a x ⊗ₜ[k] inc Y b y)) : p = q := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro v u
  induction v using Pushforward.induction (f₀) X.1.obj 1 with
  | zero => simp
  | add _ _ s t => simp only [TensorProduct.add_tmul,map_add,s,t]
  | single a _ x =>
    induction u using Pushforward.induction (f₀) Y.1.obj 1 with
    | zero => simp
    | add _ _ s t => simp only [TensorProduct.tmul_add,map_add,s,t]
    | single b _ y => exact h a b x y

theorem map_inc {X Y : C} (t : X ⟶ Y) (a : G) (x : X.1.obj.obj ⟨a⟩) :
    (A).map t (inc X a x) = inc Y a (t.f.hom.app ⟨a⟩ x) :=
  map_inj (f₀) t.f.hom rfl x

theorem tensor_inc (X Y : C) {a b d : G} (p : a*b=d) (x : X.1.obj.obj ⟨a⟩) (y : Y.1.obj.obj ⟨b⟩) :
    μ (A) X Y (inc X a x ⊗ₜ[k] inc Y b y) = inc (X ⊗ Y) d (pureTensor X.1.obj Y.1.obj p x y) := by
  subst d
  unfold fiber
  rw [comp_μ,Center.forget_μ,CategoryTheory.Functor.map_id,Category.comp_id]
  exact tensorHom_pure (f₀) X.1.obj Y.1.obj rfl rfl rfl x y

theorem unit_inc :
    ε (A) (1 : k) = inc (𝟙_ C) 1 (unitVector rfl) := by
  unfold fiber
  rw [comp_ε,Center.forget_ε,CategoryTheory.Functor.map_id,Category.comp_id]
  exact unitIso_vector (k := k) (f₀)

instance : (fiber k G).Faithful where
  map_injective {X Y} p q h := by
    apply Center.ext
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext ⟨a⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply inc_injective Y a
    exact (map_inc p a x).symm.trans (h ▸ map_inc q a x)

end CatLib.GradedVec.Total