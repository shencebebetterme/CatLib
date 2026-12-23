/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:22:13 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Conjugacy.Regular
public import CatLib.FusionCategory.Characters.Semisimplicity
public import CatLib.FusionCategory.Center.Maschke
public import Mathlib.Tactic.TFAE
public import CatLib.CategoryTheory.Semisimple.CommutativeEnd

/-! # Nondegeneracy and the semisimplicity of the character algebra -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.CharacterTable
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FusionCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    (p : PivotalStructure C)
local notation "R" => k ⊗[ℤ] GrothendieckRing C
local notation "B" => (GrothendieckRing.compositionBasis (C := C) k).baseChange k
local notation "U" => I.obj (𝟙_ C)

/-- Equation (6.7), with no assumption that the characteristic is zero. -/
def equivalence : (R) ≃ₐ[k] End (U) := by
  have h := (classFunctionMap_bijective_iff k a p (FusionCategory.isUnimodular k)).mpr
    (IsMultifusionCategory.semisimple (k := k))
  refine AlgEquiv.ofBijective (characterMap k a p) ⟨fun _ _ e =>
    h.injective (congrArg (classFunctionEquiv k a) e),?_⟩
  intro y
  obtain ⟨x,hx⟩ := h.surjective (classFunctionEquiv k a y)
  exact ⟨x,(classFunctionEquiv k a).injective hx⟩

theorem equivalence_basis (i : SimpleClass C) :
    equivalence k a p ((B) i) = characterEnd k a p i.rep := by
  change characterMap k a p _ = _
  rw [Module.Basis.baseChange_apply,GrothendieckRing.compositionBasis_apply,characterMap_of]

include p a in
/-- Shimizu 6.5, the four equivalent conditions. -/
theorem semisimple (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    List.TFAE [IsSemisimpleRing (R), categoricalDimOfIso k s ≠ 0,
      ∀ Z : Center C, IsFiniteSemisimple Z, IsFiniteSemisimple (U)] := by
  tfae_have 1 → 2 := by
    intro h
    let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
    let := Fintype.ofFinite (SimpleClass C)
    exact nonzero k p s
  tfae_have 2 → 3 := by
    intro h
    let := fusion_of_dimension_ne_zero k s h
    exact IsMultifusionCategory.semisimple (k := k)
  tfae_have 3 → 4 := fun h => h _
  tfae_have 4 → 1 := by
    intro h
    let := h.end_semisimple k
    exact (equivalence k a p).symm.toRingEquiv.isSemisimpleRing
  tfae_finish

include p a in
/-- Shimizu 6.6 concerns commutativity after extension of scalars to k. -/
theorem multiplicity_free (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (n : categoricalDimOfIso k s ≠ 0) :
    (∀ i : SimpleClass (Center C), Module.finrank k (i.rep ⟶ (U)) ≤ 1) ↔
      IsMulCommutative (R) := by
  let := fusion_of_dimension_ne_zero k s n
  have ss := IsMultifusionCategory.semisimple (k := k) (U)
  rw [← ss.commutative_iff k]
  let e := equivalence k a p
  constructor
  · intro h
    refine ⟨⟨fun x y => e.injective ?_⟩⟩
    rw [map_mul,map_mul]
    exact IsMulCommutative.is_comm.comm _ _
  · intro h
    refine ⟨⟨fun x y => e.symm.injective ?_⟩⟩
    rw [map_mul,map_mul]
    exact IsMulCommutative.is_comm.comm _ _

end CatLib.FusionCenter.CharacterTable
