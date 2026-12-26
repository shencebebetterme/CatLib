/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Center.ConjCoend.
-/
module
/-
The universal property of the object `⨁ᵢ Xᵢ* ⊗ V ⊗ Xᵢ`, and its formal consequences.
-/
public import CatLib.TensorCategory.Center.Averaging.ConjCoend

@[expose] public section
/-! # Conjugation coends -/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace ConjCoend

variable {V : C} (K : ConjCoend V)

/-- Morphisms out of a conjugation coend are determined by their composites with `u`. -/
theorem hom_ext₀ {W : C} (f f' : K.T ⟶ W) (h : ∀ Z, K.u Z ≫ Z ◁ f = K.u Z ≫ Z ◁ f') :
    f = f' := by
  have : (ρ_ K.T).hom ≫ f = (ρ_ K.T).hom ≫ f' := by
    apply K.hom_ext
    intro Z
    calc
      _ = 𝟙 _ ⊗≫ (K.u Z ≫ Z ◁ f) := by monoidal
      _ = 𝟙 _ ⊗≫ (K.u Z ≫ Z ◁ f') := by rw [h]
      _ = _ := by monoidal
  exact (cancel_epi _).mp this

/-- A natural family built from a morphism `V ⟶ Y` and the half-braiding of `Y`. -/
theorem lift_natural (Y : Center C) (g : V ⟶ Y.1) {Z Z' : C} (f : Z ⟶ Z') :
    V ◁ f ≫ g ▷ Z' ≫ (Y.2.β Z').hom = (g ▷ Z ≫ (Y.2.β Z).hom) ≫ f ▷ Y.1 := by
  rw [whisker_exchange_assoc, Y.2.naturality, Category.assoc]

section Center

variable [LeftRigidCategory C]

/-- The morphism of the centre from the conjugation coend of `V` to `Y` induced by a morphism
`V ⟶ Y.1` of `C`. -/
noncomputable def lift (Y : Center C) (g : V ⟶ Y.1) : K.center ⟶ Y where
  f := K.desc₀ (fun Z => g ▷ Z ≫ (Y.2.β Z).hom) (lift_natural Y g)
  comm U := by
    apply K.hom_ext
    intro Z
    have h := K.u_desc₀ (fun Z => g ▷ Z ≫ (Y.2.β Z).hom) (lift_natural Y g)
    set φ := K.desc₀ (fun Z => g ▷ Z ≫ (Y.2.β Z).hom) (lift_natural Y g) with hφ
    have hm := Y.2.monoidal Z U
    calc
      _ = 𝟙 _ ⊗≫ (K.u Z ≫ Z ◁ φ) ▷ U ⊗≫ Z ◁ (Y.2.β U).hom := by
        monoidal
      _ = 𝟙 _ ⊗≫ g ▷ Z ▷ U ⊗≫ ((α_ Y.1 Z U).inv ≫ (Y.2.β Z).hom ▷ U ≫ (α_ Z Y.1 U).hom ≫
            Z ◁ (Y.2.β U).hom ≫ (α_ Z U Y.1).inv) ⊗≫ 𝟙 _ := by
        rw [h]; monoidal
      _ = 𝟙 _ ⊗≫ (g ▷ (Z ⊗ U) ≫ (Y.2.β (Z ⊗ U)).hom) ⊗≫ 𝟙 _ := by
        rw [← hm]; monoidal
      _ = 𝟙 _ ⊗≫ (K.u (Z ⊗ U) ≫ (Z ⊗ U) ◁ φ) ⊗≫ 𝟙 _ := by
        rw [h]
      _ = 𝟙 _ ⊗≫ ((α_ V Z U).hom ≫ K.u (Z ⊗ U) ≫ (α_ Z U K.T).hom) ⊗≫ Z ◁ U ◁ φ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (K.u Z ▷ U ≫ (α_ Z K.T U).hom ≫ Z ◁ K.β U) ⊗≫ Z ◁ U ◁ φ := by
        rw [K.u_β]
      _ = _ := by
        simp only [halfBraiding_β_hom]; monoidal

/-- Restricting the induced morphism along the inclusion of `V` gives back the morphism. -/
theorem ι_lift (Y : Center C) (g : V ⟶ Y.1) : K.ι ≫ (K.lift Y g).f = g := by
  have h := K.u_desc₀ (fun Z => g ▷ Z ≫ (Y.2.β Z).hom) (lift_natural Y g) (𝟙_ C)
  dsimp only [lift, ι]
  calc
    _ = (ρ_ V).inv ≫ (K.u (𝟙_ C) ≫ 𝟙_ C ◁ K.desc₀ _ (lift_natural Y g)) ≫ (λ_ Y.1).hom := by
      monoidal
    _ = _ := by
      rw [h, HalfBraiding.β_unit_hom]; monoidal

/-- A morphism of the centre out of the conjugation coend is induced by its restriction
to `V`. -/
theorem lift_ι (Y : Center C) (φ : K.center ⟶ Y) : K.lift Y (K.ι ≫ φ.f) = φ := by
  ext
  apply K.hom_ext₀
  intro Z
  dsimp only [lift]
  rw [K.u_desc₀]
  have hc := φ.comm Z
  simp only [halfBraiding_β_hom] at hc
  rw [comp_whiskerRight, Category.assoc, hc, ← Category.assoc, K.ι_β]

end Center

end ConjCoend

end CategoryTheory
