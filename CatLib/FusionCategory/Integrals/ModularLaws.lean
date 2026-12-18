/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:48:05 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.ModularCharacter
public import CatLib.FusionCategory.Integrals.OppositeAction
public import CatLib.FusionCategory.Integrals.Spaces

/-! # The two modular laws for categorical integrals -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false


attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "m" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "u₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)
variable {D : C}


variable [IsAlgClosed k] (d : IsTensorInvertible D) {t : 𝟙_ C ⟶ (I.obj D).1}

/-- Shimizu (4.22). A left integral has the modular character on the right. -/
theorem right_character (h : LeftInvariant (leftAction a D) ε₀ t) :
    RightInvariant (rightAction a D) (character k a d) t := by
  apply (right_iff k a t _).mpr
  intro X
  rw [← projection_inclusion, ← action_natural_assoc (k := k) (a := a),
    action_sum k a (integration_trivial k a _ h d X) d, assoc, whisker_exchange_assoc,
    leftUnitor_naturality_assoc]

omit [IsAlgClosed k] in
include d in
theorem inverse_invertible : IsTensorInvertible (ᘁD : C) :=
  let p := d.pairing_isIso_of_second (ᘁD)
  let := p.1
  let := p.2
  ⟨D,⟨(asIso (η_ (ᘁD) D)).symm⟩,⟨asIso (ε_ (ᘁD) D)⟩⟩

omit [IsAlgClosed k] in
private theorem extend_character {T X : C} (u : IsSumOfTensorUnits T) (i : T ⟶ X ⊗ D) :
    A ◁ i ≫ (α_ A X D).inv ≫ adjointAction k a X ▷ D =
      character k a (inverse_invertible k d) ▷ T ≫ (λ_ T).hom ≫ i := by
  obtain ⟨b,rfl⟩ := (tensorRightHomEquiv T (ᘁD) D X).surjective i
  have e : A ◁ b ≫ adjointAction k a X =
      character k a (inverse_invertible k d) ▷ (T ⊗ (ᘁD : C)) ≫ (λ_ _).hom ≫ b := by
    rw [action_natural, action_sum k a u (inverse_invertible k d), assoc]
  let j := (ρ_ T).inv ≫ T ◁ η_ (ᘁD) D ≫ (α_ T (ᘁD) D).inv
  have eq : tensorRightHomEquiv T (ᘁD) D X b = j ≫ b ▷ D := by
    dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk, j]
    rw [assoc,assoc]
  rw [eq]
  rw [whiskerLeft_comp,assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight, e,
    ← leftUnitor_naturality_assoc j, ← whisker_exchange_assoc]
  generalize j = r
  monoidal

/-- Shimizu (4.23). The left character of a right integral belongs to the dual. -/
theorem left_character (h : RightInvariant (rightAction a D) ε₀ t) :
    LeftInvariant (leftAction a D) (character k a (inverse_invertible k d)) t := by
  apply (left_iff k a t _).mpr
  intro X
  let f : X ⟶ X ⊗ D := (transform k a t).app X
  let q : X ⟶ image f := factorThruImage f
  let i := image.ι f
  have e : q ≫ i = f := image.fac f
  have hf : adjointAction k a X ≫ f = ε₀ ▷ X ≫ (λ_ X).hom ≫ f :=
    (right_iff k a _ _).mp h X
  change A ◁ f ≫ _ = _ ≫ (λ_ X).hom ≫ f
  have u : IsSumOfTensorUnits (image f) := by
    apply trivial_of_action k a
    have : Epi (A ◁ q) := inferInstanceAs (Epi ((tensorLeft A).map q))
    apply (cancel_epi (A ◁ q)).mp
    apply (cancel_mono i).mp
    rw [action_natural]
    simp only [assoc, e, hf, whisker_exchange_assoc]
    erw [leftUnitor_naturality_assoc q, e]
  rw [← e, whiskerLeft_comp, assoc, extend_character k a d u, whisker_exchange_assoc,
    leftUnitor_naturality_assoc]


section
universe u
variable (K : Type u) [Field K] [IsAlgClosed K] {E : Type (u+1)} [Category.{u} E]
  [FiniteTensorCategory K E] {J : E ⥤ Center E} (b : Center.forget E ⊣ J)
  {M : E} (hM : IsDistinguishedObject M)

include hM in
/-- Corollary 4.10. Coincidence of the two integral lines detects unimodularity. -/
theorem left_eq_right_iff :
    left K b M = right K b M ↔ Nonempty (M ≅ 𝟙_ E) := by
  let inv := hM.isTensorInvertible K
  rw [← character_eq_counit K b inv]
  constructor
  · intro eq
    obtain ⟨l,nz⟩ := exists_nonzero K b hM
    obtain ⟨x,⟨hx,hl⟩,_⟩ := left_integrals K b hM l nz (𝟙 (𝟙_ E))
    have r : x ∈ right K b M := eq ▸ (show x ∈ left K b M from hx)
    have e := (right_character K b inv hx).symm.trans r
    apply (cancel_epi (λ_ (J.obj (𝟙_ E)).1).hom).mp
    calc
      _ = ((𝟙_ E) ◁ character K b inv ≫ (ρ_ (𝟙_ E)).hom ≫ x) ≫ l.f := by
        rw [assoc,assoc,hl,comp_id]; monoidal
      _ = _ := by rw [e,assoc,assoc,hl,comp_id]; monoidal
  · intro e
    obtain ⟨_,hl,hr⟩ := dimensions K b hM
    apply Submodule.eq_of_le_of_finrank_le _ (by rw [hl,hr])
    intro x hx
    have h := right_character K b inv (t := x) hx
    rw [e] at h
    exact h
end

end CatLib.FusionCenter.Integrals
