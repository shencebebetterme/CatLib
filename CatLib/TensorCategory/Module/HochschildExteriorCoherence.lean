/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:16:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildRightFace
public import CatLib.TensorCategory.Module.HochschildInnerFaces

/-! # Coherence of the exterior functor on reassociated tensor words -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v l
local notation "Word" => DavydovYetter.Multilinear.Word

namespace Words

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Rebracket the pair of tensor words at the final tensor factor. -/
def splitPair : (n : ℕ) → (w : Word Cᴹᵒᵖ n) → (x : Cᴹᵒᵖ) →
    wordPair (n+1) (snoc n w x) ≅ wordPair n w ⊗ coefficientPair x
  | 0, _, x => ρ_ (coefficientPair x) ≪≫ (λ_ (coefficientPair x)).symm
  | n+1, w, x => whiskerLeftIso (coefficientPair w.1) (splitPair n w.2 x) ≪≫ (α_ _ _ _).symm

/-- Rebracket and combine adjacent dual pairs. -/
def mergePair : (n : ℕ) → (i : Fin (n+1)) → (w : Word Cᴹᵒᵖ (n+2)) →
    wordPair (n+2) w ≅ wordPair (n+1) (merge n i w)
  | 0, ⟨0,_⟩, w => (α_ _ _ _).symm ≪≫ whiskerRightIso (Iso.prod (coefficientDualIso w.1 w.2.1) (Iso.refl _)) _
  | n+1, ⟨0,_⟩, w => (α_ _ _ _).symm ≪≫ whiskerRightIso (Iso.prod (coefficientDualIso w.1 w.2.1) (Iso.refl _)) _
  | n+1, ⟨i+1,hi⟩, w => whiskerLeftIso _ (mergePair n ⟨i,by omega⟩ w.2)

end Words

attribute [local instance] FiniteMultitensorCategory.reverseTensor
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [Abelian E] [Linear k E] [MonoidalCategory E]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
local notation "V" => Equivalence.functor (dualKernel (unmopEquiv C))
local notation "J" => T.tensor.obj
open Functor.LaxMonoidal Words

/-- The monoidal exterior comparison intertwines the rebracketing at the final slot. -/
theorem exteriorWordIso_split (n : ℕ) (w : Word Cᴹᵒᵖ n) (x : Cᴹᵒᵖ) :
    (exteriorWordIso k T (n+1) (snoc n w x)).hom ≫ (J).map (splitPair n w x).hom =
      (splitWord T V n w x).hom ≫ (exteriorWordIso k T n w).hom ▷ (J).obj (coefficientPair x) ≫
        Functor.LaxMonoidal.μ (J) (wordPair n w) (coefficientPair x) := by
  induction n with
  | zero =>
    let p := coefficientPair x
    change ((J).obj p ◁ (ε (J)) ≫ Functor.LaxMonoidal.μ (J) p _) ≫ (J).map ((ρ_ p).hom ≫ (λ_ p).inv) =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ ε (J) ▷ (J).obj p ≫ Functor.LaxMonoidal.μ (J) _ p
    rw [(J).map_comp,Category.assoc,← right_unitality_assoc]
    simp [Category.assoc]
  | succ n ih =>
    let p := coefficientPair w.1
    let z := coefficientPair x
    let a := wordPair n w.2
    let e := exteriorWordIso k T (n+1) (snoc n w.2 x)
    let f := exteriorWordIso k T n w.2
    let q := splitPair n w.2 x
    let b := splitWord T V n w.2 x
    change ((J).obj p ◁ e.hom ≫ Functor.LaxMonoidal.μ (J) p _) ≫ (J).map (p ◁ q.hom ≫ (α_ p a z).inv) =
      ((J).obj p ◁ b.hom ≫ (α_ _ _ _).inv) ≫ ((J).obj p ◁ f.hom ≫ Functor.LaxMonoidal.μ (J) p a) ▷ _ ≫ _
    rw [(J).map_comp,Category.assoc,← μ_natural_right_assoc,← whiskerLeft_comp_assoc]
    have v : e.hom ≫ (J).map q.hom = b.hom ≫ f.hom ▷ (J).obj z ≫ Functor.LaxMonoidal.μ (J) a z := ih w.2
    rw [v,whiskerLeft_comp,whiskerLeft_comp,Category.assoc,Category.assoc,associativity_inv,
      comp_whiskerRight,Category.assoc,Category.assoc,associator_inv_naturality_middle_assoc]
    rfl

private theorem merge_coherence (p q z t : C × Cᴹᵒᵖ) (b : p ⊗ q ⟶ t) {W : E} (f : W ⟶ (J).obj z) :
    ((J).obj p ◁ ((J).obj q ◁ f ≫ μ (J) q z) ≫ μ (J) p _) ≫ (J).map ((α_ p q z).inv ≫ b ▷ z) =
      ((α_ _ _ _).inv ≫ (μ (J) p q ≫ (J).map b) ▷ W) ≫ (J).obj t ◁ f ≫ μ (J) t z := by
  rw [Functor.map_comp,whiskerLeft_comp,Category.assoc,Category.assoc,associativity_inv_assoc,
    ← μ_natural_left,associator_inv_naturality_right_assoc,Category.assoc]
  simp only [Category.assoc,comp_whiskerRight]
  rw [whisker_exchange_assoc,whisker_exchange_assoc]

private theorem exteriorWordIso_merge_zero (n : ℕ) (w : Word Cᴹᵒᵖ (n+2)) :
    (exteriorWordIso k T (n+2) w).hom ≫ (J).map (mergePair n 0 w).hom =
      (mergeWord k T n 0 w).hom ≫ (exteriorWordIso k T (n+1) (merge n 0 w)).hom := by
  cases n with
  | zero =>
    exact merge_coherence k T (coefficientPair w.1) (coefficientPair w.2.1) (wordPair 0 w.2.2) _
      ((coefficientDualIso w.1 w.2.1).hom ×ₘ 𝟙 _) (exteriorWordIso k T 0 w.2.2).hom
  | succ n =>
    exact merge_coherence k T (coefficientPair w.1) (coefficientPair w.2.1) (wordPair (n+1) w.2.2) _
      ((coefficientDualIso w.1 w.2.1).hom ×ₘ 𝟙 _) (exteriorWordIso k T (n+1) w.2.2).hom

/-- The monoidal exterior comparison intertwines each adjacent merge. -/
theorem exteriorWordIso_merge (n : ℕ) (i : Fin (n+1)) (w : Word Cᴹᵒᵖ (n+2)) :
    (exteriorWordIso k T (n+2) w).hom ≫ (J).map (mergePair n i w).hom =
      (mergeWord k T n i w).hom ≫ (exteriorWordIso k T (n+1) (merge n i w)).hom := by
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ := i
    obtain rfl : i = 0 := by omega
    exact exteriorWordIso_merge_zero k T 0 w
  | succ n ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => exact exteriorWordIso_merge_zero k T (n+1) w
    | succ i =>
      let j : Fin (n+1) := ⟨i,by omega⟩
      let p := coefficientPair w.1
      change ((J).obj p ◁ (exteriorWordIso k T (n+2) w.2).hom ≫ Functor.LaxMonoidal.μ (J) p _) ≫ (J).map (p ◁ (mergePair n j w.2).hom) =
        (J).obj p ◁ (mergeWord k T n j w.2).hom ≫ (J).obj p ◁ (exteriorWordIso k T (n+1) (merge n j w.2)).hom ≫ _
      rw [Category.assoc, ← μ_natural_right, ← Category.assoc, ← whiskerLeft_comp, ih,
        whiskerLeft_comp, Category.assoc]
      rfl

end CatLib.InternalHochschild
