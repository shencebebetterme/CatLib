module

public import CatLib.Modular.HandleFormula
public import CatLib.ModularFunctor.SurfaceBlocks

/-! # Dimensions of algebraic surface blocks

The handle object is a finite sum of dual pairs, each occurring once.
The surface block of the ordered boundary labels is the invariant
space of their tensor product preceded by a tensor power of the handle.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) k
local notation "castM" => RingHom.mapMatrix (Nat.castRingHom k)

/-- The semisimple handle `H = ⨁ i, Xᵢ ⊗ Xᵢᘁ`, using representatives
on both sides and a finite enumeration for the biproduct. -/
def handleObject : C :=
  let e := (Fintype.equivFin L).symm
  ⨁ fun j => (e j).rep ⊗ (fusionDualClass k (e j)).rep

/-- The actual categorical handle object realizes the regular handle matrix. -/
theorem fusionMatrix_handleObject :
    (castM) (fusionMatrix k (handleObject (C := C) k)) = handleMatrix k := by
  let e := (Fintype.equivFin L).symm
  let V (j) := (e j).rep ⊗ (fusionDualClass k (e j)).rep
  have h : fusionMatrix k (handleObject (C := C) k) =
      ∑ i : L, fusionMatrix k (i.rep ⊗ (fusionDualClass k i).rep) := by
    rw [← Equiv.sum_comp e]
    ext i j
    rw [Matrix.sum_apply]
    exact hom_finrank_map_of_decomposition k (V := V) (Iso.refl _) (tensorRight j.rep) i.rep
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [fusionMatrix_tensor, map_mul]

/-- A chosen object representing all handle pairs followed by the boundary
labels. Maps to this object from the unit are the surface block. -/
def surfaceObject (g : ℕ) (xs : List L) : C :=
  (List.replicate g (handleObject k) ++ xs.map SimpleClass.rep).foldr (· ⊗ ·) (𝟙_ C)

variable [BraidedCategory C]

/-- The handle action and boundary insertion act on the regular representation
by the product of their fusion matrices. -/
theorem fusionMatrix_surfaceObject (g : ℕ) (xs : List L) :
    (castM) (fusionMatrix k (surfaceObject k g xs)) =
      (xs.map (labelMatrix k)).prod * (handleMatrix k) ^ g := by
  let H := handleObject (C := C) k
  have move (Y : C) : fusionMatrix k (H ⊗ Y) = fusionMatrix k Y * fusionMatrix k H := by
    rw [← fusionMatrix_tensor]
    ext i j
    exact fusionMultiplicity_congr k (β_ H Y) (Iso.refl _) (Iso.refl _)
  induction g with
  | zero =>
    rw [pow_zero, mul_one]
    unfold surfaceObject
    simp only [List.replicate_zero, List.nil_append]
    induction xs with
    | nil => simp [fusionMatrix_unit]
    | cons i xs ih =>
      simp only [List.map_cons, List.foldr_cons, List.prod_cons]
      rw [fusionMatrix_tensor, map_mul, ih]
  | succ g ih =>
    change (castM) (fusionMatrix k (H ⊗ surfaceObject k g xs)) = _
    rw [move, map_mul, ih, pow_succ, ← mul_assoc]
    rw [show (castM) (fusionMatrix k H) = _ from fusionMatrix_handleObject k]

variable (r : RibbonStructure C) (hm : r.IsModular k)
local notation "S" => r.sMatrix k
local notation "d" => ribbonSimpleDimensionOver k r

include hm in
/-- Beauville's formula for the dimension of the algebraic surface block.
The space on the left is definitionally `surfaceBlock (handleObject k) g (xs.map SimpleClass.rep)`. -/
theorem surfaceBlock_verlinde (g : ℕ) (xs : List L) :
    (∑ i : L, d i ^ 2) * (Module.finrank k (𝟙_ C ⟶ surfaceObject k g xs) : k) =
      ∑ a : L, d a ^ 2 * (xs.map (fun i => S a i / d a)).prod *
        ((∑ i : L, d i ^ 2) / d a ^ 2) ^ g := by
  rw [← handle_vacuum_formula k r hm, ← fusionMatrix_surfaceObject]
  have h : fusionMatrix k (surfaceObject k g xs) u u =
      Module.finrank k (𝟙_ C ⟶ surfaceObject k g xs) :=
    (Linear.homCongr k (fusionUnitClassRepIso k)
      (whiskerLeftIso _ (fusionUnitClassRepIso k) ≪≫ ρ_ _)).finrank_eq
  rw [← h]
  rfl

end CatLib.ModularFunctor
