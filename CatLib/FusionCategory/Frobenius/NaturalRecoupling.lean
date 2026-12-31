/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:17:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RegularBraidSplitting
public import CatLib.FusionCategory.Deformation.AssociatorEquivalence

/-! # A natural tensorator for a profinite change of associator -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

/-- The automorphism is oriented from the initial tensor product to
the one with modified associator. The underlying bifunctor is unchanged. -/
structure Adjustment (s : System C κ) (f : FreePair) where
  e : ∀ A B : C, (A ⊗ B) ≅ (A ⊗ B)
  natural : ∀ {A B X Y : C} (x : A ⟶ X) (y : B ⟶ Y),
    (e A B).hom ≫ (x ⊗ₘ y) = (x ⊗ₘ y) ≫ (e X Y).hom
  law : ∀ A B D : C,
    (e (A ⊗ B) D).hom ≫ ((e A B).hom ⊗ₘ 𝟙 D) ≫ (s.assoc f A B D).hom =
      (α_ A B D).hom ≫ (e A (B ⊗ D)).hom ≫ (𝟙 A ⊗ₘ (e B D).hom)

variable {s : System C κ} {f : FreePair}

def adjusted (e : ∀ A B : C, (A ⊗ B) ≅ (A ⊗ B))
    (h : ∀ {A B X Y : C} (x : A ⟶ X) (y : B ⟶ Y),
      (x ⊗ₘ y) ≫ (e X Y).inv = (e A B).inv ≫ (x ⊗ₘ y))
    (u : ∀ A B D : C, ((e A B).hom ⊗ₘ 𝟙 D) ≫ (e (A ⊗ B) D).hom ≫ (α_ A B D).hom =
      (s.assoc f A B D).hom ≫ (𝟙 A ⊗ₘ (e B D).hom) ≫ (e A (B ⊗ D)).hom) :
    Adjustment s f where
  e A B := (e A B).symm
  natural x y := (h x y).symm
  law A B D := by
    apply (cancel_mono ((𝟙 A ⊗ₘ (e B D).hom) ≫ (e A (B ⊗ D)).hom)).mp
    simp only [Iso.symm_hom,Category.assoc,← u,tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id,Iso.inv_hom_id_assoc,Category.comp_id,id_tensorHom_id,Category.id_comp]

end Cable

namespace Tree
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Cable
attribute [local instance] RigidForm.fusion RigidForm.rigid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {P : N.RigidForm ℂ}

open Filter Topology Slots
attribute [local instance] simple_line
variable [BraidedCategory P.Space] (s : System P.Space κ) {U : P.Space}
    (t : Four.Lift U κ) (d : Dominates U) (f : FreePair) (w : PentagonWord f)

theorem modified_assoc (X Y Z : P.Space) :
    assocHom (modified s t d f w) X Y Z = (s.assoc f X Y Z).hom := by
  change _ = ((candidate s t d f w).associator X Y Z).hom
  apply N.leftTriple_hom_ext
  intros
  rw [Rules.assocHom_pure,(candidate s t d f w).forward_on_pure]
  rfl

theorem in_orbit {g : N.VertexGauge ℂ} (m : MatchesWord P (action s) f g) :
    modified s t d f w = g • P.data := by
  apply Recoupling.coordinates_injective
  rw [modified_coordinates]
  funext i
  obtain ⟨b,a,u,c,r,x,y⟩ := i
  cases b
  · exact congrArg (fun z => z x y) (m.toRight a u c r).symm
  exact congrArg (fun z => z y x) (m.toLeft a u c r).symm

include t d in
theorem adjustment {g : N.VertexGauge ℂ} (m : MatchesWord P (action s) f g)
    (h : PentagonWord f) : Nonempty (Adjustment s f) := by
  refine ⟨adjusted (fun X Y => g.tensorIso X Y) (fun x y => VertexGauge.natural g⁻¹ x y) ?_⟩
  intro A B D
  have q := VertexGauge.associativity g (A := P.data) (B := g • P.data)
    (by intros; rw [Recoupling.smul_forward,gaugeForward,changeBasis_intertwines]) A B D
  rw [← in_orbit s t d f h m,modified_assoc] at q
  exact q

open FusionCenter

include t d in
theorem eventually_adjustment (r : RibbonStructure P.Space) :
    ∀ᶠ f in 𝓝 (1 : FreePair), PentagonWord f → Nonempty (Adjustment s f) := by
  let := SimpleClass.fintype ℂ P.Space
  obtain ⟨U,o,u,b⟩ := (realizes s t d).nearby (atPlace r s)
  filter_upwards [o.mem_nhds u] with f y w
  obtain ⟨g,m⟩ := b f y w
  exact adjustment s t d f m w
end Tree


end CatLib.Frobenius.Growth
