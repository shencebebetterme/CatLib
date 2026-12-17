/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:26:48 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.Separation

/-! # Isolating the carrier kernel by averaging

Tensoring with a vector in the subcategory and projecting back to the
unit multiplies a vanishing relation by a matrix coefficient. Repeating
this isolates the terms indexed by the carrier kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
local notation "D" => EquivariantObject G C
local notation "cc" => conjugateCarrier
variable (k : Type*) [Field k] [FusionCategory k C] [TensorGroupAction k G C]
local notation "I" => 𝟙_ (EquivariantObject G C)
variable {P : ObjectProperty (EquivariantObject G C)}
variable [Fintype G]

def VanishesOn (P : ObjectProperty (EquivariantObject G C)) (X : D) (w : G → k) : Prop :=
  ∀ Y : D, P Y → ∀ f : X.obj ⟶ Y.obj, ∑ t : G, w t • cc t X Y f = 0

variable {k} {X : EquivariantObject G C} {w : G → k}

/-- The space of vanishing weights is stable under multiplication by coefficients. -/
theorem VanishesOn.mul_coeff (h : VanishesOn k P X w) (hp : IsTensorSubcategory P)
    {V : D} (v : P V) (p : 𝟙_ C ⟶ V.obj) (r : V.obj ⟶ 𝟙_ C) {a : G → k}
    (ha : ∀ t, cc t I V p ≫ r = a t • 𝟙 (𝟙_ C)) :
    VanishesOn k P X (fun t => a t * w t) := by
  intro Y y f
  let j := (ρ_ X).inv
  have eq := h (Y ⊗ V) (hp.tensor y v) (j.hom ≫ (f ⊗ₘ p))
  have e := congrArg (fun z => z ≫ (𝟙 Y.obj ⊗ₘ r) ≫ (ρ_ Y.obj).hom) eq
  simp only [Preadditive.sum_comp,zero_comp, Linear.smul_comp,
    conjugateCarrier_comp _ X (X ⊗ I) (Y ⊗ V),conjugateCarrier_fixed _ j,
    conjugateCarrier_tensor _ X Y I V,Category.assoc,tensorHom_comp_tensorHom_assoc,
    Category.comp_id,ha] at e
  have scalar (z : X.obj ⟶ Y.obj) (b : k) :
      j.hom ≫ (z ⊗ₘ (b • 𝟙 (𝟙_ C))) ≫ (ρ_ Y.obj).hom = b • z := by
    change (ρ_ X.obj).inv ≫ _ ≫ _ = _
    rw [show z ⊗ₘ (b • 𝟙 (𝟙_ C)) = b • (z ▷ (𝟙_ C)) by
      simp [tensorHom_def,MonoidalLinear.whiskerLeft_smul,Linear.comp_smul],
      Linear.smul_comp,Linear.comp_smul,rightUnitor_naturality,Iso.inv_hom_id_assoc]
  simpa only [scalar,smul_smul,mul_comm] using e

theorem VanishesOn.prune (h : VanishesOn k P X w) (hp : IsTensorSubcategory P)
    {g : G} (hg : g ∉ carrierKernel P) :
    ∃ u : G → k, VanishesOn k P X u ∧ u g = 0 ∧
      (∀ t ∈ carrierKernel P, u t = w t) ∧ ∀ t, w t = 0 → u t = 0 := by
  obtain ⟨V,v,p,r,a,ha,sep⟩ := exists_separating_coefficient k hp hg
  refine ⟨fun t => (a t - a g) * w t,?_,by simp,fun t ht => by simp [sep t ht],
    fun t ht => by simp [ht]⟩
  intro Y y f
  simp only [sub_mul,sub_smul,Finset.sum_sub_distrib,
    h.mul_coeff hp v p r ha Y y f, mul_smul (a g), ← Finset.smul_sum,h Y y f,smul_zero,sub_zero]

/-- A vanishing average on the entire subcategory stays zero when restricted to H. -/
theorem VanishesOn.kernel (h : VanishesOn k P X (fun _ => 1)) (hp : IsTensorSubcategory P) :
    VanishesOn k P X (fun g => if g ∈ carrierKernel P then 1 else 0) := by
  have step (S : Finset G) : ∃ u : G → k, VanishesOn k P X u ∧
      (∀ t ∈ carrierKernel P, u t = 1) ∧ ∀ t ∈ S, t ∉ carrierKernel P → u t = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_,h,fun _ _ => rfl,by simp⟩
    | @insert g S _ ih =>
      obtain ⟨w,hw,one,off⟩ := ih
      by_cases hg : g ∈ carrierKernel P
      · exact ⟨w,hw,one,fun t ht hn => off t
          ((Finset.mem_insert.mp ht).resolve_left (fun e => hn (e.symm ▸ hg))) hn⟩
      obtain ⟨u,hu,z,eq,supp⟩ := hw.prune hp hg
      refine ⟨u,hu,fun t ht => (eq t ht).trans (one t ht),?_⟩
      intro t ht hn
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact z
      · exact supp _ (off t ht hn)
  obtain ⟨u,hu,one,off⟩ := step Finset.univ
  convert hu using 1
  funext t
  split
  · exact (one t ‹_›).symm
  · exact (off t (Finset.mem_univ _) ‹_›).symm

end CatLib.EquivariantObject
