/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The trace, dimension and double-braiding pairing of a braided monoidal category with duals and
a twist, through the trace calculus for two-sided duals.
-/
public import CatLib.TensorCategory.Pivotal.Linear
public import CatLib.TensorCategory.Pivotal.Twist
public import CatLib.TensorCategory.Ribbon

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # Traces in a braided monoidal category with a twist -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The left duality of `X` determined by an automorphism `θ` of the identity functor: the
pairing `(Xᘁ, X)` whose evaluation `X ⊗ Xᘁ ⟶ 𝟙` is `θ_X ⊗ 𝟙`, the braiding, and the evaluation
of the right dual. -/
@[instance_reducible]
def twistedPairing (θ : 𝟭 C ≅ 𝟭 C) (X : C) : ExactPairing Xᘁ X :=
  Pivotal.twistedSwap X Xᘁ (θ.app X)

/-- The evaluation of `Xᘁ` after the Drinfeld morphism is the evaluation of `X` after the
braiding. -/
theorem drinfeldMorphism_whiskerRight_comp_evaluation (X : C) :
    drinfeldMorphism X ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by
  dsimp only [drinfeldMorphism]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Xᘁ : C) ⊗≫
          (((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) ▷ (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) ≫
            𝟙_ C ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Xᘁ : C) ⊗≫
          (Xᘁ : C) ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ⊗≫
          ((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The trace with respect to `θ` without double duals: the coevaluation of `X`, then
`θ_X ∘ f` on the left factor, the braiding, and the evaluation of `X`. -/
theorem ribbonTrace_eq_braiding_comp_evaluation (θ : 𝟭 C ≅ 𝟭 C) {X : C} (f : X ⟶ X) :
    ribbonTrace θ f =
      η_ X (Xᘁ : C) ≫ (f ≫ θ.hom.app X) ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by
  dsimp only [ribbonTrace, quantumTraceToDoubleDual, leftQuantumTrace]
  rw [← drinfeldMorphism_whiskerRight_comp_evaluation]
  simp

/-- The trace with respect to `θ` is the right trace for the two-sided dual `Xᘁ` of `X`, the
second pairing being the one twisted by `θ`. -/
theorem ribbonTrace_eq_rightTrace (θ : 𝟭 C ≅ 𝟭 C) {X : C} (f : X ⟶ X) :
    ribbonTrace θ f = @Pivotal.rightTrace C _ _ X Xᘁ _ (twistedPairing θ X) f := by
  let _ := twistedPairing θ X
  rw [ribbonTrace_eq_braiding_comp_evaluation]
  dsimp only [Pivotal.rightTrace]
  rw [Pivotal.twistedSwap_evaluation]
  simp [Pivotal.swapEvaluation]

/-- For the pairings twisted by a natural automorphism `θ`, the two mates of every morphism
agree. -/
theorem matesAgree_twistedPairing (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (f : X ⟶ Y) :
    @Pivotal.MatesAgree C _ _ X Xᘁ Y Yᘁ _ (twistedPairing θ X) _ (twistedPairing θ Y) f :=
  Pivotal.matesAgree_twistedSwap X Xᘁ Y Yᘁ (θ.app X) (θ.app Y) f (by
    simpa using (θ.hom.naturality f).symm)

/-- The trace with respect to `θ` is cyclic, across objects: `Tr (g ∘ f) = Tr (f ∘ g)` for
`f : X ⟶ Y` and `g : Y ⟶ X`. -/
theorem ribbonTrace_comm (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    ribbonTrace θ (f ≫ g) = ribbonTrace θ (g ≫ f) := by
  let _ := twistedPairing θ X
  let _ := twistedPairing θ Y
  rw [ribbonTrace_eq_rightTrace, ribbonTrace_eq_rightTrace]
  exact Pivotal.rightTrace_cyclic X Xᘁ Y Yᘁ f (matesAgree_twistedPairing θ f) g

/-- The trace with respect to `θ` is invariant under conjugation by an isomorphism. -/
theorem ribbonTrace_conj (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (e : X ≅ Y) (f : X ⟶ X) :
    ribbonTrace θ (e.inv ≫ f ≫ e.hom) = ribbonTrace θ f := by
  rw [ribbonTrace_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The tensor product of two endomorphisms of the unit object is their composite, up to the
left unitor. -/
theorem tensorHom_comp_leftUnitor_unit (f g : 𝟙_ C ⟶ 𝟙_ C) :
    (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ f ≫ g := by
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    ← rightUnitor_naturality_assoc]

omit [RightRigidCategory C] in
/-- A twist is the identity on the unit object: `θ_𝟙 = id`. -/
theorem IsTwist.app_unit {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have h1 : θ.hom.app (𝟙_ C ⊗ 𝟙_ C) = θ.hom.app (𝟙_ C) ⊗ₘ θ.hom.app (𝟙_ C) := by
    rw [h (𝟙_ C) (𝟙_ C), hβ, Category.id_comp, Category.id_comp]
  have hnat : (λ_ (𝟙_ C)).hom ≫ θ.hom.app (𝟙_ C) =
      θ.hom.app (𝟙_ C ⊗ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := θ.hom.naturality (λ_ (𝟙_ C)).hom
  rw [h1, tensorHom_comp_leftUnitor_unit] at hnat
  have h2 : θ.hom.app (𝟙_ C) ≫ 𝟙 (𝟙_ C) = θ.hom.app (𝟙_ C) ≫ θ.hom.app (𝟙_ C) :=
    (Category.comp_id _).trans ((cancel_epi (λ_ (𝟙_ C)).hom).mp hnat)
  exact ((cancel_epi (θ.hom.app (𝟙_ C))).mp h2).symm

/-- If `θ` is the identity on the unit object (as for a twist), the unit object has
dimension `𝟙`. -/
theorem ribbonDim_unit (θ : 𝟭 C ≅ 𝟭 C) (h : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C)) :
    ribbonDim θ (𝟙_ C) = 𝟙 (𝟙_ C) := by
  dsimp only [ribbonDim]
  rw [ribbonTrace_eq_braiding_comp_evaluation, h, Category.id_comp, id_whiskerRight,
    Category.id_comp]
  exact Pivotal.coevaluation_comp_swapEvaluation_unit _

/-- Tensor compatibility of the pairings twisted by a twist `θ`: the twisted pairing of
`X ⊗ Y` with its chosen dual and the tensor product of the twisted pairings of `X` and `Y`
with `Yᘁ ⊗ Xᘁ` are identified by the canonical isomorphism of duals. -/
theorem matesAgree_twistedPairing_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C) :
    @Pivotal.MatesAgree C _ _ (X ⊗ Y) (X ⊗ Y)ᘁ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) _ (twistedPairing θ (X ⊗ Y)) _
      (@ExactPairing.tensor C _ _ Yᘁ Xᘁ Y X (twistedPairing θ Y) (twistedPairing θ X))
      (𝟙 (X ⊗ Y)) :=
  Pivotal.matesAgree_twistedSwap_tensor X Xᘁ Y Yᘁ (X ⊗ Y)ᘁ (θ.app X) (θ.app Y) (θ.app (X ⊗ Y))
    (by simpa [Pivotal.monodromy] using hθ X Y)

/-- For a twist `θ`, the trace on `V ⊗ X` computed with the chosen dual of `V ⊗ X` is the
trace computed with the tensor pairings on `Xᘁ ⊗ Vᘁ`. -/
theorem ribbonTrace_eq_rightTrace_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {V X : C}
    (h : V ⊗ X ⟶ V ⊗ X) :
    ribbonTrace θ h = @Pivotal.rightTrace C _ _ (V ⊗ X) (Xᘁ ⊗ Vᘁ) _
      (@ExactPairing.tensor C _ _ Xᘁ Vᘁ X V (twistedPairing θ X) (twistedPairing θ V)) h := by
  let _ := twistedPairing θ X
  let _ := twistedPairing θ V
  rw [ribbonTrace_eq_rightTrace]
  exact @Pivotal.rightTrace_eq_of_matesAgree C _ _ (V ⊗ X) (V ⊗ X)ᘁ (Xᘁ ⊗ Vᘁ) _
    (twistedPairing θ (V ⊗ X)) _ _ (matesAgree_twistedPairing_tensor hθ V X) h

/-- For a twist `θ`, the trace of an endomorphism of `V ⊗ X` is the trace on `V` of its
partial trace over `X`. -/
theorem ribbonTrace_eq_ribbonTrace_rightPartialTrace {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {V X : C}
    (h : V ⊗ X ⟶ V ⊗ X) :
    ribbonTrace θ h = ribbonTrace θ
      (@Pivotal.rightPartialTrace C _ _ X Xᘁ _ (twistedPairing θ X) V V h) := by
  let _ := twistedPairing θ X
  let _ := twistedPairing θ V
  rw [ribbonTrace_eq_rightTrace_tensor hθ, ribbonTrace_eq_rightTrace,
    Pivotal.rightTrace_tensor X Xᘁ h]

/-- The trace of the double braiding depends on the two objects only up to isomorphism. -/
theorem sPairing_congr (θ : 𝟭 C ≅ 𝟭 C) {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    sPairing θ X Y = sPairing θ X' Y' := by
  have h : (e ⊗ᵢ e').inv ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (e ⊗ᵢ e').hom =
      (β_ X' Y').hom ≫ (β_ Y' X').hom := by
    simp
  dsimp only [sPairing]
  rw [← h, ribbonTrace_conj]

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The trace with respect to `θ` is additive. -/
theorem ribbonTrace_add (θ : 𝟭 C ≅ 𝟭 C) {X : C} (f g : X ⟶ X) :
    ribbonTrace θ (f + g) = ribbonTrace θ f + ribbonTrace θ g := by
  let _ := twistedPairing θ X
  simp only [ribbonTrace_eq_rightTrace]
  exact Pivotal.rightTrace_add _ _ _ _

end Preadditive

section Linear

variable {k : Type*} [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- The trace with respect to `θ` is `k`-linear. -/
theorem ribbonTrace_smul (θ : 𝟭 C ≅ 𝟭 C) {X : C} (a : k) (f : X ⟶ X) :
    ribbonTrace θ (a • f) = a • ribbonTrace θ f := by
  let _ := twistedPairing θ X
  simp only [ribbonTrace_eq_rightTrace]
  exact Pivotal.rightTrace_smul _ _ _ _

end Linear

end CatLib.TensorCategory
