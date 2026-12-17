/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:03:39 +08:00
-/
module

public import CatLib.TensorCategory.Module.SerreSubcategory
public import CatLib.TensorCategory.Module.DoubleDualOrbit
public import CatLib.TensorCategory.Semisimple.UnitDecomposition
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion

/-! # Columns of a multitensor category (EGNO 7.17.5)

For a summand `U ↪ 𝟙`, its column consists of the objects `X` with
`X ⊗ U ≅ X` via the inclusion and the right unitor. Equivalently, tensoring
with the complementary quotient gives zero, so this is a Serre subcategory.
Right multiplication by `U` projects the regular module onto this column.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped CatLib.SerreSubcategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]
    {U : C} (u : Retract U (𝟙_ C))

/-- Right support on a summand of the tensor unit. -/
def column : ObjectProperty C := fun X => IsIso (X ◁ u.i)

/-- The column `⊕ⱼ Cⱼᵢ` for the summand `U = 𝟙ᵢ`. -/
abbrev Column := (column u).FullSubcategory

/-- On the column, the projection given by tensoring on the right by `U`
is canonically isomorphic to the identity. -/
def columnIso (X : Column u) : X.obj ⊗ U ≅ X.obj := by
  letI : IsIso (X.obj ◁ u.i) := X.property
  exact asIso (X.obj ◁ u.i) ≪≫ ρ_ X.obj

@[simp] theorem columnIso_hom (X : Column u) :
    (columnIso u X).hom = X.obj ◁ u.i ≫ (ρ_ X.obj).hom := rfl

/-- Left multiplication preserves right support. -/
theorem columnClosed : IsModuleSubcategory C (column u) := by
  intro A X h
  let : IsIso (X ◁ u.i) := h
  change IsIso ((A ⊗ X) ◁ u.i)
  rw [show (A ⊗ X) ◁ u.i = (α_ A X U).hom ≫ A ◁ (X ◁ u.i) ≫ (α_ A X (𝟙_ C)).inv by
    simp]
  infer_instance

instance columnAction : MonoidalLeftAction C (Column u) :=
  fullSubcategoryAction (column u) (columnClosed u)

section Abelian

variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C]

/-- The complementary quotient detects membership in the column. -/
theorem mem_column_iff (X : C) : column u X ↔ IsZero (X ⊗ cokernel u.i) := by
  let S := ShortComplex.cokernelSequence u.i
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
    (inferInstanceAs (Mono u.i)) (inferInstanceAs (Epi (cokernel.π u.i)))
  let := (tensorLeftAdjunction X (Xᘁ)).isRightAdjoint
  have ht := hs.map_of_exact (tensorLeft X)
  let : Mono (X ◁ u.i) := ht.mono_f
  let : Epi (X ◁ cokernel.π u.i) := ht.epi_g
  change IsIso (X ◁ u.i) ↔ _
  constructor
  · intro e
    exact IsZero.of_epi_eq_zero (X ◁ cokernel.π u.i)
      (ht.exact.epi_f_iff.mp (inferInstanceAs (Epi (X ◁ u.i))))
  · intro z
    let : Epi (X ◁ u.i) := ht.exact.epi_f_iff.mpr (z.eq_zero_of_tgt _)
    exact isIso_of_mono_of_epi _

instance columnSerre : (column u).IsSerreClass := by
  let := (tensorRightAdjunction (ᘁ(cokernel u.i)) (cokernel u.i)).isRightAdjoint
  have eq : column u = ObjectProperty.inverseImage (IsZero (C := C))
      (tensorRight (cokernel u.i)) := by
    funext X
    exact propext (mem_column_iff u X)
  rw [eq]
  infer_instance

end Abelian

section Finite

variable (k : Type*) [Field k] {A : Type*} [Category* A] [FiniteMultitensorCategory k A]
    {V : A} (v : Retract V (𝟙_ A))

/-- The summand of the unit itself belongs to its column. -/
def columnUnit : Column v :=
  ⟨V, MultiringCategory.isIso_whiskerLeft_unit_subobject k v.i⟩

/-- The column carries the original bilinear action by left multiplication. -/
theorem columnLinear : LinearModuleCategory A (Column v) k := by
  let := regularLinearModuleCategory k (C := A)
  exact (columnClosed v).linearModuleCategory k

include k in
/-- Projectives act by projectives, since they already do in the regular module. -/
theorem columnExact : IsExactModuleAction A (Column v) :=
  (columnClosed v).isExactModuleAction (fun P _ X => projective_tensor_right P X)

/-- Projection onto the column, `X ↦ X ⊗ V`, as a module functor. -/
def project : RightExactModuleFunctor A A (Column v) k := by
  letI := columnLinear k v
  exact DualModuleCategory.orbitModuleFunctor k (columnUnit k v)

/-- Projection of a separator still separates maps between column objects. -/
theorem project_separator {P : A} (sep : IsSeparator P) :
    IsSeparator ((project k v).obj.toFunctor.obj P) := by
  rw [isSeparator_def]
  intro X Y f g h
  apply (column v).hom_ext
  apply sep.def
  intro a
  let b : (project k v).obj.toFunctor.obj P ⟶ X :=
    (column v).homMk (a ▷ V ≫ (columnIso v X).hom)
  have e := congrArg (fun t => t.hom) (h b)
  change (a ▷ V ≫ (columnIso v X).hom) ≫ f.hom =
    (a ▷ V ≫ (columnIso v X).hom) ≫ g.hom at e
  have p : (ρ_ P).inv ≫ P ◁ v.r ≫ a ▷ V ≫ (columnIso v X).hom = a := by
    rw [columnIso_hom, whisker_exchange_assoc]
    have q : X.obj ◁ v.r ≫ X.obj ◁ v.i = 𝟙 _ := by
      let : IsIso (X.obj ◁ v.i) := X.property
      apply (cancel_epi (X.obj ◁ v.i)).mp
      simp [← whiskerLeft_comp_assoc, v.retract]
    rw [← Category.assoc (X.obj ◁ v.r), q, Category.id_comp]
    simp
  simpa only [Category.assoc, reassoc_of% p] using
    congrArg (fun z => (ρ_ P).inv ≫ P ◁ v.r ≫ z) e

/-- A projective generator of the regular module projects to a projective
generator of the column. -/
theorem columnFinite : FiniteAbelianCategory k (Column v) := by
  obtain ⟨P, hp, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := A) k
  let Q := (project k v).obj.toFunctor.obj P
  let : Projective Q := SerreSubcategory.projective (column v) Q (projective_tensor_right P V)
  exact FiniteAbelianCategory.ofProjectiveSeparator k Q (project_separator k v sep)

end Finite
end CatLib.BlockMorita
