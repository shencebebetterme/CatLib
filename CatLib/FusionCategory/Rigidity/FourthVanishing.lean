/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:24:51 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FourthFaces
public import CatLib.FusionCategory.Rigidity.NonzeroDimension

/-! # Vanishing of the fourth obstruction group

In the fourth cocycle equation we can integrate the last variable. The right
whiskering contributes the obstruction itself and the five remaining terms
form the third differential. No division by an integer is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.PentagonFamily
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] (p : PentagonFamily C)

section Split
variable [HasSplitCentralUnit k C]

/-- Average the fourth input, retaining naturality in the first three. -/
theorem exists_three_average (hn : p.Natural) :
    ∃ b : AssociatorCochain C, ∀ W X Y, Averages k (𝟭 C) (p.exposed W X Y) (b.atTriple W X Y) := by
  have ex (W X Y : C) : ∃ a, Averages k (𝟭 C) (p.exposed W X Y) a := by
    apply exists_average
    intro Z Z' f
    simpa only [id_tensorHom,whiskerLeft_id] using! p.exposed_natural hn (𝟙 W) (𝟙 X) (𝟙 Y) f
  choose b hb using ex
  have nat {W X Y W' X' Y' : C} (f : W ⟶ W') (g : X ⟶ X') (h : Y ⟶ Y') :
      ((f ⊗ₘ g) ⊗ₘ h) ≫ b W' X' Y' = b W X Y ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
    apply ((hb W' X' Y').precomp ((f ⊗ₘ g) ⊗ₘ h)).unique
    apply ((hb W X Y).postcomp (f ⊗ₘ (g ⊗ₘ h))).congr
    intro Z
    simpa only [tensorHom_id] using! (p.exposed_natural hn f g h (𝟙 Z)).symm
  let t : AssociatorCochain C := {
    app W := {
      app X := {
        app Y := b W X Y
        naturality := by
          intro Y Y' h
          simpa only [id_tensorHom,whiskerLeft_id] using! nat (𝟙 W) (𝟙 X) h }
      naturality := by
        intro X X' g
        ext Y
        simpa only [id_tensorHom,tensorHom_id] using! nat (𝟙 W) g (𝟙 Y) }
    naturality := by
      intro W W' f
      ext X Y
      simpa only [tensorHom_id,id_whiskerRight] using! nat f (𝟙 X) (𝟙 Y) }
  exact ⟨t,hb⟩

/-- The homotopy identity for a closed family, in the five coordinates of the
linearized pentagon. -/
theorem d₃_average (hc : p.Closed) {b : AssociatorCochain C}
    (hb : ∀ W X Y, Averages k (𝟭 C) (p.exposed W X Y) (b.atTriple W X Y)) :
    d₃ C k b = p := by
  funext W X Y Z
  let a := (α_ W X Y).hom ▷ Z
  let t := (α_ W (X ⊗ Y) Z).hom
  let r := W ◁ (α_ X Y Z).hom
  have h₀ := ((hb W X Y).whiskerRight Z).postcomp (t ≫ r)
  have h₁ := ((hb W (X ⊗ Y) Z).postcomp r).precomp a
  have h₂ := ((hb X Y Z).whiskerLeft W).precomp (a ≫ t)
  have h₃ := averages_const k (𝟭 C) (p W X Y Z)
  have h₄ := (hb (W ⊗ X) Y Z).postcomp (α_ W X (Y ⊗ Z)).hom
  have h₅ := (hb W X (Y ⊗ Z)).precomp (α_ (W ⊗ X) Y Z).hom
  simp only [d₃, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_iff_eq_add, ← add_assoc]
  rw [← Category.assoc a t]
  apply ((h₀.add h₁).add h₂).unique
  apply ((h₃.add h₄).add h₅).congr
  intro T
  simpa [a,t,r] using! (p.exposed_faces hc W X Y Z T).symm

/-- Exactness at degree four. The primitive vanishes on any triple on
which the four-cochain vanishes identically in its last argument. -/
theorem exact_of_closed (hn : p.Natural) (hc : p.Closed) :
    ∃ b : AssociatorCochain C, d₃ C k b = p ∧
      ∀ W X Y, (∀ Z, p W X Y Z = 0) → b.atTriple W X Y = 0 := by
  obtain ⟨b,hb⟩ := p.exists_three_average k hn
  refine ⟨b,p.d₃_average k hc hb,?_⟩
  intro W X Y h
  apply (hb W X Y).unique
  apply (averages_const k (𝟭 C) 0).congr
  intro Z
  simp [exposed,h]

end Split

/-- The fourth cohomology vanishes in arbitrary characteristic when the
categorical dimension is nonzero (the obstruction step of EGNO 9.16.1). -/
theorem exact_of_dimension_ne_zero
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hd : categoricalDimOfIso k s ≠ 0) (hn : p.Natural) (hc : p.Closed) :
    ∃ b : AssociatorCochain C, d₃ C k b = p ∧
      ∀ W X Y, (∀ Z, p W X Y Z = 0) → b.atTriple W X Y = 0 := by
  let := HasSplitCentralUnit.of_dimension_ne_zero s hd
  exact p.exact_of_closed k hn hc

end CatLib.DavydovYetter.PentagonFamily
