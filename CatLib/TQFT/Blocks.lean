module

public import CatLib.ModularFunctor.SurfaceBlocks
public import CatLib.Modular.HopfLink
public import CatLib.TensorCategory.Basic
public import CatLib.CategoryTheory.Monoidal.MonoidalStrictification
public import CatLib.CategoryTheory.Linear.SemisimpleSewingRigid

/-!
# The categorical state space of a marked connected surface

Use the handle `H = ⨁ i, Xᵢ ⊗ Xᵢᘁ` and the convention of
Bakalov–Kirillov, *Lectures on Tensor Categories and Modular Functors*,
Corollary 5.5.4. Outgoing labels occur in order after the handles. All
tensors are associated to the right, ending in the tensor unit.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.ModularFunctor

section Words
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The tensor `X₁ ⊗ (⋯ ⊗ (Xₙ ⊗ 𝟙))` used by `surfaceBlock`. -/
abbrev word (L : List C) : C := L.foldr (· ⊗ ·) (𝟙_ C)

theorem word_eq_eval (L : List C) : word L = Strictification.eval L := by
  induction L with
  | nil => rfl
  | cons X L ih => exact congrArg (X ⊗ ·) ih

/-- Concatenation of boundaries, `⟦A⟧ ⊗ ⟦B⟧ ≅ ⟦A ++ B⟧`. -/
def wordAppendIso (A B : List C) : word A ⊗ word B ≅ word (A ++ B) :=
  (eqToIso (word_eq_eval A) ⊗ᵢ eqToIso (word_eq_eval B)) ≪≫
    Strictification.appendIso A B ≪≫ eqToIso (word_eq_eval (A ++ B)).symm

end Words

variable (k : Type*) [Field k] (C : Type*) [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- One handle contributes `⨁ i, Xᵢ ⊗ Xᵢᘁ` with a summand for each simple class. -/
abbrev handle (k : Type*) [Field k] (C : Type*) [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] : C := handleObject (fun i : SimpleClass C => i.rep)

/-- The block `Hom(𝟙, H^⊗g ⊗ ⟦L⟧)` with its inherited linear structure. -/
abbrev block (g : ℕ) (L : List C) := surfaceBlock (handle k C) g L

/-- The underlying vector space of a block is finite dimensional. -/
theorem block_finite (g : ℕ) (L : List C) : Module.Finite k (block k C g L) := inferInstance

end CatLib.ModularFunctor
