/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:05:33 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.KaroubianRadical
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual
public import CatLib.TensorCategory.Pivotal.FiniteLengthTrace
public import CatLib.TensorCategory.Pivotal.SphericalQuotient

/-! # The two trace radicals of a Karoubian pivotal category

Etingof–Ostrik, *On semisimplification of tensor categories*, Theorem 2.6.
Duality exchanges right and left negligibility and reverses tensor products.
The dimension hypothesis compares the radicals entry by entry, so we need
no assertion about simultaneous vanishing of traces on decomposable objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalStructure
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance 2000] RightRigidCategory.rightDual
variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (p : PivotalStructure C) {X Y Z W : C}

/-- The right pivotal trace, as a cyclic family of linear maps. -/
def rightCyclicTrace : CyclicTrace k C (𝟙_ C ⟶ 𝟙_ C) where
  tr X := {
    toFun := fun f => p.rightTrace f
    map_add' := by
      intros
      simp [rightTrace, Preadditive.add_comp, Preadditive.comp_add]
    map_smul' := by
      intros
      simp [rightTrace, Linear.smul_comp, Linear.comp_smul] }
  cyclic := p.rightTrace_cyclic

local notation "T" => p.cyclicTrace k
local notation "R" => p.rightCyclicTrace k

/-- Vanishing on nilpotents passes to the opposite closure. -/
theorem right_killsNilpotents (hn : (p.cyclicTrace k).KillsNilpotents) : (R).KillsNilpotents := by
  rintro X f ⟨n,h⟩
  change p.rightTrace f.asHom = 0
  rw [rightTrace_eq_leftTrace_mate]
  let g : End (Xᘁ : C) := End.of (rightAdjointMate f.asHom)
  apply hn g
  refine ⟨n, End.ext ?_⟩
  have e (m : ℕ) : (g ^ m).asHom = rightAdjointMate ((f ^ m).asHom) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ' f, End.mul_asHom, End.mul_asHom, comp_rightAdjointMate, ih]
  rw [e, h]
  simp [rightAdjointMate]

/-- Taking a right mate identifies the right radical with the left radical. -/
theorem mem_rightRadical_iff (f : X ⟶ Y) :
    f ∈ (R).radical X Y ↔ rightAdjointMate f ∈ (T).radical (Yᘁ) (Xᘁ) := by
  have e (g : Y ⟶ X) :
      p.rightTrace (f ≫ g) = p.leftTrace (rightAdjointMate f ≫ rightAdjointMate g) := by
    rw [p.rightTrace_cyclic, rightTrace_eq_leftTrace_mate, comp_rightAdjointMate]
  constructor
  · intro hf a
    obtain ⟨g,rfl⟩ := (rightAdjointMateEquiv Y X).surjective a
    rw [rightAdjointMateEquiv_apply]
    exact (e g).symm.trans (hf g)
  intro hf g
  exact (e g).trans (hf _)

/-- The right radical is closed under tensoring on the left for any pivot. -/
theorem tensor_rightRadical (g : Z ⟶ W) {f : X ⟶ Y} (hf : f ∈ (R).radical X Y) :
    g ⊗ₘ f ∈ (R).radical (Z ⊗ X) (W ⊗ Y) := by
  rw [mem_rightRadical_iff] at hf ⊢
  have h := (T).sandwich (p.radical_tensor k hf (rightAdjointMate g))
    (rightDualTensorIso W Y).hom (rightDualTensorIso Z X).inv
  rw [← Category.assoc, ← rightDualTensor_natural, Category.assoc, Iso.hom_inv_id,
    Category.comp_id] at h
  exact h

/-- Agreement of the two radicals suffices for the pivotal quotient
to inherit its tensor operations. -/
theorem tensorStable_of_radical_eq (e : ∀ A B, (T).radical A B = (R).radical A B) :
    TensorStable (T).relation where
  left := by
    intro X Y Z f g h a
    have fg : f - g ∈ (R).radical Y Z := by
      rw [← e]
      intro u
      rw [Preadditive.sub_comp, map_sub, sub_eq_zero]
      exact h u
    have w := p.tensor_rightRadical k (𝟙 X) fg
    rw [← e] at w
    have u := w a
    rw [id_tensorHom, show X ◁ (f - g) = X ◁ f - X ◁ g from (tensorLeft X).map_sub,
      Preadditive.sub_comp, map_sub, sub_eq_zero] at u
    exact u
  right := by
    intro Y Z f g X h a
    have fg : f - g ∈ (T).radical Y Z := by
      intro u
      rw [Preadditive.sub_comp, map_sub, sub_eq_zero]
      exact h u
    have u := p.radical_tensor k fg (𝟙 X) a
    rw [tensorHom_id, show (f - g) ▷ X = f ▷ X - g ▷ X from (tensorRight X).map_sub,
      Preadditive.sub_comp, map_sub, sub_eq_zero] at u
    exact u

variable [IsAlgClosed k] [HasBinaryBiproducts C] [IsIdempotentComplete C]
    [∀ A : C, FiniteDimensional k (A ⟶ A)] (hn : (p.cyclicTrace k).KillsNilpotents)
    (hd : ∀ A : C, Indecomposable A → (p.leftTrace (𝟙 A) = 0 ↔ p.rightTrace (𝟙 A) = 0))
include hn hd

/-- Etingof–Ostrik 2.6. Only the zero loci of dimensions on indecomposables
enter the comparison. -/
theorem karoubian_radical_eq (A B : C) : (T).radical A B = (R).radical A B :=
  (T).radical_eq_of_dimensions hn (R) (p.right_killsNilpotents k hn) hd A B

/-- The negligible maps of a Karoubian category satisfying the two trace
conditions form a two-sided tensor ideal. -/
theorem karoubian_tensorStable : TensorStable (T).relation :=
  p.tensorStable_of_radical_eq k (p.karoubian_radical_eq k hn hd)

end CatLib.PivotalStructure
