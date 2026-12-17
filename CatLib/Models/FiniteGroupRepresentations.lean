/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.FiniteVectorSpaces
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import Mathlib.RepresentationTheory.FinGroupCharZero
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Rep.Iso

/-! # Finite-dimensional representations of a finite group

Maschke's theorem decomposes a group-algebra module into simple submodules.
The regular representation contains every simple representation up to isomorphism.
Together these facts give the fusion structure of EGNO Example 4.1.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidAlgebra
namespace CatLib.FiniteGroupRepresentations

universe u
variable (k G : Type u) [Field k] [Group G]

/-- Forget the finite-dimensionality of a representation. -/
abbrev inclusion := forget₂ (FDRep k G) (Rep k G)

/-- The fully faithful functor to modules over the group algebra. -/
abbrev modules := inclusion k G ⋙ Rep.toModuleMonoidAlgebra

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Passing to the restricted-scalar type synonym keeps the dimension over `k`. -/
theorem finite_restrictScalars (M : Type u) [AddCommGroup M] [Module k[G] M]
    [Module k M] [IsScalarTower k k[G] M] [Module.Finite k M] :
    Module.Finite k (RestrictScalars k k[G] M) := by
  let e : RestrictScalars k k[G] M ≃ₗ[k] M :=
    { RestrictScalars.addEquiv k k[G] M with
      map_smul' := fun r x ↦ (RestrictScalars.addEquiv_map_smul _ _ _ r x).trans
        (IsScalarTower.algebraMap_smul k[G] r _) }
  exact Module.Finite.equiv e.symm

set_option backward.isDefEq.respectTransparency false in
/-- Regard a finite-dimensional group-algebra module as a finite-dimensional representation. -/
def ofModule (M : Type u) [AddCommGroup M] [Module k[G] M] [Module k M]
    [IsScalarTower k k[G] M] [Module.Finite k M] : FDRep k G := by
  exact @FDRep.of k G _ _ (RestrictScalars k k[G] M) _ (RestrictScalars.module k k[G] M)
    (finite_restrictScalars k G M) (Representation.ofModule M)

/-- Recovering the group-algebra module of `ofModule` gives the original module. -/
def ofModuleIso (M : Type u) [AddCommGroup M] [Module k[G] M] [Module k M]
    [IsScalarTower k k[G] M] [Module.Finite k M] :
    (modules k G).obj (ofModule k G M) ≅ ModuleCat.of k[G] M :=
  Rep.counitIso (ModuleCat.of k[G] M)

variable [Finite G] [NeZero (Nat.card G : k)]

/-- Maschke's finite decomposition, regarded as a biproduct of simple representations. -/
theorem semisimple (V : FDRep k G) : IsFiniteSemisimple V := by
  classical
  let W := (inclusion k G).obj V
  let M := W.ρ.asModule
  have : Module.Finite k W := inferInstanceAs (Module.Finite k V)
  have : Module.Finite k M := inferInstanceAs (Module.Finite k W.ρ.asModule)
  have : Module.Finite k[G] M := Module.Finite.of_restrictScalars_finite k k[G] M
  obtain ⟨n, S, e, hs⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp k[G] M
  have finitePiece (i : Fin n) : Module.Finite k (S i) := by
    exact inferInstanceAs (Module.Finite k ((S i).restrictScalars k))
  let T (i : Fin n) := ofModule k G (S i)
  have component (i : Fin n) : (modules k G).obj (T i) ≅ ModuleCat.of k[G] (S i) :=
    ofModuleIso k G (S i)
  let _ : (modules k G).Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨n, T, fun i ↦ ?_, ⟨(modules k G).preimageIso ?_⟩⟩
  · have := hs i
    have : Simple (ModuleCat.of k[G] (S i)) := simple_iff_isSimpleModule.mpr (hs i)
    have : Simple ((modules k G).obj (T i)) := Simple.of_iso (component i)
    exact (modules k G).simple_of_simple_obj _
  · let objectIso := (e.trans (DirectSum.linearEquivFunOnFintype k[G] _ _)).toModuleIso
    exact objectIso ≪≫ (ModuleCat.biproductIsoPi (fun i ↦ ModuleCat.of k[G] (S i))).symm ≪≫
      biproduct.mapIso (fun i ↦ (component i).symm) ≪≫ ((modules k G).mapBiproduct T).symm

/-- The left regular representation, realized as the group algebra acting on itself. -/
abbrev regular : FDRep k G := ofModule k G k[G]

omit [NeZero (Nat.card G : k)] in
/-- Sending one to a nonzero vector gives a nonzero intertwiner from the regular
representation to any simple representation `X`. -/
theorem exists_nonzero_regular_hom (X : FDRep k G) [Simple X] :
    ∃ f : regular k G ⟶ X, f ≠ 0 := by
  let F := modules k G
  have : Nontrivial (F.obj X) := not_subsingleton_iff_nontrivial.mp fun h ↦ by
    apply id_nonzero X
    apply F.map_injective
    ext v
    exact h.elim _ _
  obtain ⟨x, hx⟩ := exists_ne (0 : F.obj X)
  let φ : ModuleCat.of k[G] k[G] ⟶ F.obj X := ModuleCat.ofHom ((LinearMap.id.smulRight x))
  have hφ : φ ≠ 0 := by
    intro h
    apply hx
    have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : k[G])
    change (1 : k[G]) • x = 0 at eq
    simpa using eq
  let e := ofModuleIso k G k[G]
  refine ⟨F.preimage (e.hom ≫ φ), fun h ↦ hφ ?_⟩
  apply (cancel_epi e.hom).1
  simpa using congrArg F.map h

/-- Every simple representation is isomorphic to one of the finitely many
simple summands in a Maschke decomposition of the regular representation. -/
instance finite_simpleClasses : Finite (SimpleClass (FDRep k G)) := by
  classical
  obtain ⟨n, V, hs, ⟨e⟩⟩ := semisimple k G (regular k G)
  let classes (j : Fin n) := @SimpleClass.of _ _ _ (V j) (hs j)
  apply Finite.of_surjective classes
  intro i
  obtain ⟨f, hf⟩ := exists_nonzero_regular_hom k G i.rep
  obtain ⟨j, hj⟩ : ∃ j, biproduct.ι V j ≫ e.inv ≫ f ≠ 0 := by
    by_contra! allZero
    apply hf
    apply (cancel_epi e.inv).1
    apply biproduct.hom_ext'
    simpa using allZero
  have := hs j
  let p := biproduct.ι V j ≫ e.inv ≫ f
  have := isIso_of_hom_simple hj
  exact ⟨j, (SimpleClass.of_eq_iff.mpr ⟨asIso p⟩).trans i.of_rep⟩

/-- The Hom spaces are finite dimensional, and every object has finite length. -/
instance locallyFinite : LocallyFinite k (FDRep k G) where
  hom_finite _ _ := inferInstance
  finite_length X := (semisimple k G X).hasFiniteLength

omit [Finite G] [NeZero (Nat.card G : k)] in
/-- The endomorphisms of the trivial representation on the line are the scalars. -/
theorem unit_scalars : Function.Bijective (algebraMap k (End (𝟙_ (FDRep k G)))) := by
  let F := Action.forget (FGModuleCat k) G
  refine ⟨?_, fun f ↦ ?_⟩
  · intro a b h
    apply (FiniteVectorSpaces.unit_scalars k).injective
    apply End.ext
    have eq := congrArg (fun t : End (𝟙_ (FDRep k G)) ↦ F.map t.asHom) h
    change F.map (a • 𝟙 _) = F.map (b • 𝟙 _) at eq
    change a • 𝟙 (𝟙_ (FGModuleCat k)) = b • 𝟙 _
    simp only [Functor.map_smul, F.map_id] at eq
    exact eq
  obtain ⟨a, ha⟩ := (FiniteVectorSpaces.unit_scalars k).surjective
    (End.of (F.map f.asHom))
  refine ⟨a, End.ext (F.map_injective ?_)⟩
  change F.map (a • 𝟙 _) = F.map f.asHom
  rw [Functor.map_smul, F.map_id]
  exact congrArg End.asHom ha

/-- The usual dual representation supplies rigidity through the right rigid
structure of finite-dimensional vector spaces and its symmetric braiding. -/
scoped instance rigid : RigidCategory (FDRep k G) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- EGNO Example 4.1.2. Finite-dimensional representations of the finite group `G`
are fusion over any field `k` in which the group order is nonzero. -/
instance fusion [RigidCategory (FDRep k G)] : IsFusionCategory k (FDRep k G) := by
  let _ : IsMultitensorCategory k (FDRep k G) := {}
  exact IsFusionCategory.ofSemisimple k _ (semisimple k G) (unit_scalars k G)

end CatLib.FiniteGroupRepresentations
