/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:09:19 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComponentBimodule

/-!
# Cancelling a homogeneous component

Restriction of left tensoring to a nonempty component is fully faithful
for right module transformations over the neutral component. Contracting
at any nonzero homogeneous object recovers the unique coefficient.
This is the morphism argument in Gelaki–Naidu–Nikshych, Proposition 3.1.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

namespace TensorContraction
variable {C : Type*} [Category* C] [MonoidalCategory C] {A B U V : C}
    (r : Retract (𝟙_ C) (A ⊗ B))

/-- Close the right strand with a splitting of the unit. -/
def contract (d : U ⊗ A ⟶ V ⊗ A) : U ⟶ V :=
  (ρ_ _).inv ≫ U ◁ r.i ≫ (α_ _ _ _).inv ≫ d ▷ B ≫ (α_ _ _ _).hom ≫ V ◁ r.r ≫ (ρ_ _).hom

@[simp] theorem contract_whisker (f : U ⟶ V) : contract r (f ▷ A) = f := by
  unfold contract
  rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
    r.retract, whiskerLeft_id]
  monoidal

/-- The induced splitting of a test object. -/
def expand (X : C) : Retract X (A ⊗ (B ⊗ X)) :=
  ((Retract.ofIso (λ_ X).symm).trans (r.map (tensorRight X))).trans
    (Retract.ofIso (α_ A B X))

theorem contract_tensor (d : U ⊗ A ⟶ V ⊗ A) (X : C) :
    contract r d ▷ X =
      U ◁ (expand r X).i ≫ (α_ _ _ _).inv ≫ d ▷ (B ⊗ X) ≫
        (α_ _ _ _).hom ≫ V ◁ (expand r X).r := by
  change _ = U ◁ (((λ_ X).inv ≫ r.i ▷ X) ≫ (α_ A B X).hom) ≫ (α_ _ _ _).inv ≫
    d ▷ (B ⊗ X) ≫ (α_ _ _ _).hom ≫ V ◁ ((α_ A B X).inv ≫ r.r ▷ X ≫ (λ_ X).hom)
  unfold contract
  monoidal

end TensorContraction

namespace FusionGrading
open scoped Classical
open TensorContraction
variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
    (hf : Function.Surjective γ.degree) {U V : C}

/-- Split the coevaluation of a simple object using the injective unit. -/
def unitRetract (k : Type*) [Field k] [FusionCategory k C] (m : C) [Simple m] :
    Retract (𝟙_ C) (m ⊗ mᘁ) := by
  let := FusionCategory.simpleUnit (C := C) k
  let := (coevaluation_mono_evaluation_epi m (mᘁ : C) (id_nonzero m)).1
  let := FusionCategory.projective k (𝟙_ C)
  let := injective_of_projective (𝟙_ C)
  let a := η_ m (mᘁ : C)
  exact ⟨a, Injective.factorThru (𝟙 _) a, Injective.comp_factorThru ..⟩

include hf in
/-- The whole homogeneous component detects equality after right whiskering. -/
theorem cancel_component (g : G) {f h : U ⟶ V}
    (e : ∀ X, γ.component k C g X → f ▷ X = h ▷ X) : f = h := by
  obtain ⟨i, hi⟩ := hf g
  let m := i.rep
  let r := unitRetract k m
  simpa only [contract_whisker] using congrArg (contract r) (e m ((γ.component_simple_rep g i).mpr hi))

include hf in
/-- Right tensoring on a whole component reflects isomorphisms. -/
theorem isIso_of_component (a : U ⟶ V) (g : G)
    (h : ∀ X : γ.Component g, IsIso (a ▷ X.obj)) : IsIso a := by
  let : Mono a := ⟨fun {T} f p q => γ.cancel_component hf g (fun X hx => by
    let := h ⟨X,hx⟩
    apply (cancel_mono (a ▷ X)).mp
    rw [← comp_whiskerRight, ← comp_whiskerRight, q])⟩
  let : Epi a := ⟨fun {T} f p q => γ.cancel_component hf g (fun X hx => by
    let := h ⟨X,hx⟩
    apply (cancel_epi (a ▷ X)).mp
    rw [← comp_whiskerRight, ← comp_whiskerRight, q])⟩
  exact isIso_of_mono_of_epi a

include hf in
/-- The coefficient theorem for families defined only on the homogeneous component. -/
theorem existsUnique_component_map_on (g : G)
    (d : ∀ X : C, γ.component k C g X → (U ⊗ X ⟶ V ⊗ X))
    (nat : ∀ {X Y : C} (hx : γ.component k C g X) (hy : γ.component k C g Y) (f : X ⟶ Y),
      U ◁ f ≫ d Y hy = d X hx ≫ V ◁ f)
    (mod : ∀ X Y (hx : γ.component k C g X) (_hy : γ.component k C 1 Y)
      (hxy : γ.component k C g (X ⊗ Y)),
      d (X ⊗ Y) hxy = (α_ _ _ _).inv ≫ d X hx ▷ Y ≫ (α_ _ _ _).hom) :
    ∃! f : U ⟶ V, ∀ X (hx : γ.component k C g X), d X hx = f ▷ X := by
  obtain ⟨i, hi⟩ := hf g
  let m := i.rep
  have hm := (γ.component_simple_rep g i).mpr hi
  let r := unitRetract k m
  have eq (X : C) (hx : γ.component k C g X) : d X hx = contract r (d m hm) ▷ X := by
    have hy : γ.component k C 1 (mᘁ ⊗ X) := by
      simpa using γ.tensor_support (γ.rightDual_support hm) hx
    have hmy : γ.component k C g (m ⊗ (mᘁ ⊗ X)) := by simpa using γ.tensor_support hm hy
    rw [contract_tensor, ← Category.assoc _ _ (V ◁ (expand r X).r),
      ← Category.assoc _ _ (V ◁ (expand r X).r), ← mod m _ hm hy hmy,
      ← Category.assoc, nat hx hmy, Category.assoc, ← whiskerLeft_comp, Retract.retract, whiskerLeft_id, Category.comp_id]
  exact ⟨_,eq,fun f h => γ.cancel_component hf g (fun X hx => (h X hx).symm.trans (eq X hx))⟩

include hf in
/-- A natural family compatible with the right action of the neutral
component is tensoring by a unique morphism. -/
theorem existsUnique_component_map (g : G) (d : ∀ X : C, U ⊗ X ⟶ V ⊗ X)
    (nat : ∀ {X Y : C} (f : X ⟶ Y), U ◁ f ≫ d Y = d X ≫ V ◁ f)
    (mod : ∀ X Y, γ.component k C g X → γ.component k C 1 Y →
      d (X ⊗ Y) = (α_ _ _ _).inv ≫ d X ▷ Y ≫ (α_ _ _ _).hom) :
    ∃! f : U ⟶ V, ∀ X, γ.component k C g X → d X = f ▷ X := by
  exact γ.existsUnique_component_map_on hf g (fun X _ => d X)
    (fun _ _ f => nat f) (fun X Y hx hy _ => mod X Y hx hy)

end FusionGrading
end CatLib
