module

public import CatLib.TQFT.HandleSewing
public import CatLib.TQFT.Vacuum
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-!
# Ground-state degeneracy for pointed fusion categories

When every simple object is invertible, the coevaluation identifies
each summand of the handle with the tensor unit. Thus the genus-`g`
space consists of one copy of the genus-zero block for each `g`-tuple
of simple classes. The argument needs neither braiding nor modularity.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace CatLib.ModularFunctor
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (p : IsPointedTensorCategory (C := C))
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "S" => SimpleClass C

/-- A handle in a pointed category gives one copy of the original block
per simple object, via the inverses of `η_ X Xᘁ`. -/
def pointedStep (g : ℕ) (L : List C) : block k C (g+1) L ≃ₗ[k] (S → block k C g L) :=
  let W := word (List.replicate g (handle k C) ++ L)
  Linear.homCongr k (Iso.refl (𝟙_ C)) (exposeHandle k C g L) ≪≫ₗ
    mappedBiproductComponents k (tensorRight W) (fun i : S => i.rep ⊗ (i.repᘁ : C)) (𝟙_ C) ≪≫ₗ
    LinearEquiv.piCongrRight fun i : S =>
      letI := ((p i.rep inferInstance).pairing_isIso (i.repᘁ : C)).2
      Linear.homCongr k (Iso.refl (𝟙_ C))
        (whiskerRightIso (asIso (η_ i.rep (i.repᘁ : C))).symm W ≪≫ λ_ W)

/-- Simple-label coordinates for pointed blocks,
`V(g,L) ≃ₗ[k] (S^g → V(0,L))`. -/
def pointedCoordinates (L : List C) :
    (g : ℕ) → block k C g L ≃ₗ[k] ((Fin g → S) → block k C 0 L)
  | 0 => (LinearEquiv.funUnique _ k _).symm
  | g+1 =>
    pointedStep k p g L ≪≫ₗ
      LinearEquiv.piCongrRight (fun _ : S => pointedCoordinates L g) ≪≫ₗ
      (LinearEquiv.curry _ _ _ _).symm ≪≫ₗ
      LinearEquiv.funCongrLeft k _ (Fin.consEquiv (fun _ : Fin (g+1) => S)).symm

/-- A closed pointed surface has a basis indexed by `g`-tuples of colors. -/
def pointedClosed (g : ℕ) : block k C g [] ≃ₗ[k] ((Fin g → S) → k) :=
  pointedCoordinates k p [] g ≪≫ₗ
    LinearEquiv.piCongrRight fun _ : Fin g → S => sphereZero k (handle k C)

include p

/-- The exact natural-number dimension is `rank(C)^g dim V(0,L)`. -/
theorem pointed_finrank (g : ℕ) (L : List C) :
    Module.finrank k (block k C g L) =
      (Fintype.card S) ^ g * Module.finrank k (block k C 0 L) := by
  rw [(pointedCoordinates k p L g).finrank_eq, Module.finrank_pi_fintype]
  simp

theorem pointed_closed_finrank (g : ℕ) :
    Module.finrank k (block k C g []) = (Fintype.card S) ^ g := by
  rw [(pointedClosed k p g).finrank_eq, Module.finrank_pi]
  simp

/-- Charge conservation for simple colors. The block vanishes unless the
ordered tensor product is the unit, in which case its dimension is `|S|^g`. -/
theorem pointed_selection [IsAlgClosed k] (g : ℕ) (A : List S) :
    Module.finrank k (block k C g (A.map SimpleClass.rep)) =
      if Nonempty (𝟙_ C ≅ word (A.map SimpleClass.rep)) then Fintype.card S ^ g else 0 := by
  have inv : IsTensorInvertible (word (A.map SimpleClass.rep)) := by
    induction A with
    | nil => exact isTensorInvertible_unit
    | cons i _ ih => exact (p i.rep inferInstance).tensor ih
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  have := inv.simple
  rw [pointed_finrank k p]
  change _ * Module.finrank k (𝟙_ C ⟶ word (A.map SimpleClass.rep)) = _
  rw [finrank_hom_simple_simple k, mul_ite, mul_zero, mul_one]

end CatLib.ModularFunctor
