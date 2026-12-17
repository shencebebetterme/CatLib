/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:06:13 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockDimension
public import CatLib.FusionCategory.Center.MultifusionColumn

/-! # Diagonal multifusion blocks for arbitrary summands of the unit

For a retract U of the tensor unit, the full block Cᵤᵤ has its original
tensor product and unit U. Right translation identifies it with the
reversed module dual of its column. This gives finite length and rigidity.
The full inclusion into C splits all monomorphisms, hence the block is
semisimple even when U is decomposable or zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [MultifusionCategory k C] {U : C} (u : Retract U (𝟙_ C))

/-- The full block supported on U on both sides has its ambient tensor and
linear structures. No condition on the simple constituents of U is needed. -/
@[instance_reducible] def blockMultifusion : MultifusionCategory k (Block u u) := by
  let := columnLinear k u
  let := columnFinite k u
  let dual := DualModuleCategory.reverseFiniteMultitensorOfExact k (columnExact k u)
  let : RigidCategory (DualModuleCategory C (Column u) k)ᴹᵒᵖ := dual.rigid
  let := diagonalMonoidal k u
  let e := diagonalEquivalence k u
  let : e.functor.Linear k := diagonalEquivalenceLinear k u
  let : e.functor.Monoidal := diagonalEquivalenceMonoidal k u
  let : HasFiniteProducts (Block u u) := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let := abelianOfEquivalence e.functor
  let := rigidCategoryOfEquivalence e.toAdjunction
  let := FiniteAbelianCategory.ofLinearEquivalence k e
  let := diagonalMonoidalPreadditive k u
  let := diagonalMonoidalLinear k u
  let : IsMultitensorCategory k (Block u u) := {}
  let : IsMultifusionCategory k (Block u u) := {
    semisimple := fun X => FusionCenter.semisimple_of_injectives
      (FusionCenter.injective_of_fullyFaithful_to_multifusion k (block u u).ι)
      (LocallyFinite.finite_length (k := k) X) }
  exact MultifusionCategory.ofExisting k _

omit [IsAlgClosed k] in
/-- A simple in the diagonal is simple in the ambient multifusion category. -/
theorem simple_diagonal_obj (X : Block u u) [Simple X] : Simple X.obj := by
  constructor
  intro Y f _
  let : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let : Injective Y := injective_of_projective _
  let r : Retract Y X.obj := ⟨f, Injective.factorThru (𝟙 Y) f, Injective.comp_factorThru ..⟩
  let Y' : Block u u := ⟨Y, block_of_retract u u r X.property⟩
  let P := block u u
  let f' : Y' ⟶ X := P.homMk f
  let : Mono f' := P.ι.mono_of_mono_map (show Mono (P.ι.map f') from inferInstanceAs (Mono f))
  change IsIso (P.ι.map f') ↔ P.ι.map f' ≠ 0
  rw [isIso_iff_of_reflects_iso f' P.ι, ne_eq, P.ι.map_eq_zero_iff, Simple.mono_isIso_iff_nonzero]

/-- The labels of the diagonal are distinct labels of its ambient category. -/
def diagonalLabels : SimpleClass (Block u u) ↪ SimpleClass C where
  toFun i := @SimpleClass.of _ _ _ i.rep.obj (simple_diagonal_obj k u i.rep)
  inj' := by
    intro i j eq
    let := simple_diagonal_obj k u i.rep
    let := simple_diagonal_obj k u j.rep
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp eq
    simpa only [SimpleClass.of_rep] using
      SimpleClass.of_eq_iff.mpr ⟨(block u u).isoMk (X := i.rep) (Y := j.rep) e⟩

attribute [local instance] blockMultifusion

/-- A diagonal fusion coefficient is the same coefficient in the ambient category. -/
theorem diagonalMultiplicity_multifusion (i j t : SimpleClass (Block u u)) :
    fusionMultiplicity k i.rep j.rep t.rep = fusionMultiplicity k ((diagonalLabels k u i).rep)
      ((diagonalLabels k u j).rep) ((diagonalLabels k u t).rep) := by
  let h (l : SimpleClass (Block u u)) := simple_diagonal_obj k u l.rep
  let iso (l : SimpleClass (Block u u)) : (diagonalLabels k u l).rep ≅ l.rep.obj :=
    @SimpleClass.repOfIso C _ _ l.rep.obj (h l)
  let F := (block u u).ι
  let e := LinearEquiv.ofBijective (F.mapLinearMap k (X := t.rep) (Y := i.rep ⊗ j.rep))
    ⟨F.map_injective, F.map_surjective⟩
  exact e.finrank_eq.trans (fusionMultiplicity_congr k (iso i).symm (iso j).symm (iso t).symm)

end CatLib.BlockMorita
