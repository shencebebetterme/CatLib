/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:09:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContractionDefect
public import CatLib.FusionCategory.Frobenius.OuterDecomposition

/-! # Local determinant loss for the actual cup pullback

At one simple label take the two subspaces obtained by killing the
quotient and by factoring through the dual image. Any decomposition
of a cup gives an element of the next middle space. Its bound follows
by projecting to the endpoint along all preceding contractions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ScalarLift
open CategoryTheory MonoidalCategory Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {P B : C} (q : P ⟶ B) (F : C ⥤ C) (Y : C)

/-- Insert the varying middle object between the two outer factors
with a fixed tail of previously contracted slots. -/
def around (L D R : C) : C ⥤ C := tensorRight D ⋙ tensorRight R ⋙ tensorLeft L

def aroundAdj (L D R : C) :
    (tensorLeft (Lᘁ : C) ⋙ tensorRight (ᘁR : C) ⋙ tensorRight (ᘁD : C)) ⊣ around (k := k) L D R :=
  ((tensorLeftAdjunction L (Lᘁ)).comp (tensorRightAdjunction (ᘁR) R)).comp
    (tensorRightAdjunction (ᘁD) D)

def killed : Submodule k (Y ⟶ F.obj (P ⊗ (Pᘁ : C))) :=
  LinearMap.ker (Linear.rightComp k Y (F.map (q ▷ (Pᘁ : C))))

def dualImage : Submodule k (Y ⟶ F.obj (P ⊗ (Pᘁ : C))) :=
  LinearMap.range (Linear.rightComp k Y (F.map (P ◁ qᘁ)))

variable {F Y} [IsSplitEpi q] {G : C ⥤ C} (adj : G ⊣ F)
local notation "A" => killed (k := k) q F Y
local notation "S" => dualImage (k := k) q F Y

include adj in
theorem cup_mem (a : Y ⟶ F.obj (𝟙_ C)) : a ≫ F.map (η_ P (Pᘁ)) ∈ A ⊔ S := by
  obtain ⟨b, ⟨c, hc⟩, hb⟩ := cup_parts q adj a
  exact Submodule.mem_sup.mpr ⟨_, show _ ∈ A from LinearMap.mem_ker.mpr hb, b,
    show b ∈ S from ⟨c,hc⟩, sub_add_cancel _ _⟩

variable {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (e f : Basis ι k W) (d d₀ : Basis κ k (Y ⟶ F.obj (P ⊗ (Pᘁ : C))))

include adj in
theorem middle_loss (hn : 𝟙 P ≠ 0) (hs : SplitsSum v d₀ A S)
    (ρ : (Y ⟶ F.obj (𝟙_ C)) →ₗ[k] W)
    (insert : ∀ x, ∃ a, ρ a = x ∧ coordSupNorm v d (a ≫ F.map (η_ P (Pᘁ))) ≤ coordSupNorm v e x)
    (contract : ∀ u : Y ⟶ F.obj (T q),
      coordSupNorm v f (ρ (u ≫ F.map (scalar q))) ≤ coordSupNorm v d (u ≫ F.map (embed q))) :
    detValue v e f ≤ (FiltrationSquare.ofSubmodules v hv d d₀ A S hs).theta := by
  let h : (Y ⟶ F.obj (𝟙_ C)) →ₗ[k] ↥(A ⊔ S) :=
    (Linear.rightComp k Y (F.map (η_ P (Pᘁ)))).codRestrict _ (cup_mem q adj)
  have hi : Function.Injective h := by
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    exact fun x y he => cup_injective adj hn (congrArg Subtype.val he)
  refine contraction_defect v hv e f d d₀ A S hs h hi ρ insert ?_
  intro a z b he
  have hz : (z : Y ⟶ _) ≫ F.map (q ▷ (Pᘁ : C)) = 0 := z.property
  have hd : a ≫ F.map (η_ P (Pᘁ)) - b.val = z.val :=
    sub_eq_iff_eq_add.mpr he.symm
  obtain ⟨u, hu, hb⟩ := (decompose_outer q adj a b.val).mpr
    ⟨b.property, by rw [hd, hz]⟩
  simpa only [hu, hb] using contract u

end CatLib.Frobenius.ScalarLift
