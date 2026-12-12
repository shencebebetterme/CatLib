module

public import CatLib.TQFT.BlockMaps
public import CatLib.TQFT.SignedWord
public import CatLib.TQFT.Verlinde

/-!
# Verlinde formula with oriented boundary circles

Use the sign convention of the ribbon calculus. An incoming boundary
colored `i` contributes the right dual of the actual representative `Xᵢ`.
The chosen representative of its simple class need only be isomorphic to
that dual. Transport of the entire block precedes the dimension calculation.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.ModularFunctor
open TQFT FusionCenter
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- Outgoing labels contribute `i` and incoming labels contribute `iᘁ`. -/
def orientedClass : Strand (SimpleClass C) → SimpleClass C
  | .up i => i
  | .down i => fusionDualClass k i

/-- Pass from a simple representative to the object attached to the ribbon. -/
def orientedIso (a : Strand (SimpleClass C)) :
    (orientedClass k a).rep ≅ Word.label SimpleClass.rep a :=
  match a with
  | .up i => Iso.refl i.rep
  | .down i => @SimpleClass.repOfIso _ _ _ (i.repᘁ) (simple_rightDual k i.rep)

variable [Fintype (SimpleClass C)]

/-- The marked block uses the actual color `Xᵢ` or `Xᵢᘁ` of each boundary. -/
abbrev markedBlock (g : ℕ) (A : List (Strand (SimpleClass C))) :=
  block k C g (A.map (Word.label SimpleClass.rep))

/-- The signed word and the list of oriented simple classes give isomorphic
state spaces, even when double duals are not definitionally equal. -/
def markedBlockEquiv (g : ℕ) (A : List (Strand (SimpleClass C))) :
    block k C g ((A.map (orientedClass k)).map SimpleClass.rep) ≃ₗ[k] markedBlock k g A := by
  rw [List.map_map]
  exact blockCongr k (Iso.refl _) (U := SimpleClass.rep ∘ orientedClass k)
    (V := Word.label SimpleClass.rep) (orientedIso k) g A

variable [BraidedCategory C] (r : RibbonStructure C)

/-- With `s = S / D`, the dimension is the sum of
`s₀ⱼ^(2−2g−n) ∏ₐ sᵢₐⱼ`, dualizing each incoming simple label. -/
theorem marked_verlinde (hm : r.IsModular k) (D : k)
    (hD : D ^ 2 = ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2)
    (g : ℕ) (A : List (Strand (SimpleClass C))) :
    (Module.finrank k (markedBlock k g A) : k) =
      ∑ j : SimpleClass C,
        surfaceS k r D (fusionUnitClass k) j ^ ((2 : ℤ) - 2 * g - A.length) *
        (A.map fun a => surfaceS k r D (orientedClass k a) j).prod := by
  rw [← (markedBlockEquiv k g A).finrank_eq, verlinde k r hm D hD, List.length_map]
  simp only [List.map_map, Function.comp_def]

end CatLib.ModularFunctor
