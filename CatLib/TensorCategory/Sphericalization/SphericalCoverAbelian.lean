/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.SphericalCoverEquivalence
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! # The abelian and linear structures on sphericalization -/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCover

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

section Linear
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C}

/-- The linear subspace of maps intertwining the two lifts. -/
def homSubmodule (A B : SphericalCover δ) : Submodule ℂ (A.obj ⟶ B.obj) where
  carrier := {f | f ≫ B.lift.1.hom = A.lift.1.hom ≫ (doubleDual C).map f}
  zero_mem' := by simp [doubleDual, rightAdjointMate]
  add_mem' {f g} hf hg := by
    have hadd {U V : C} (u v : U ⟶ V) : (u + v)ᘁ = uᘁ + vᘁ := by
      simp [rightAdjointMate, Preadditive.add_comp, Preadditive.comp_add]
    have hm : (doubleDual C).map (f+g) = (doubleDual C).map f + (doubleDual C).map g :=
      (congrArg rightAdjointMate (hadd f g)).trans (hadd _ _)
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    rw [Preadditive.add_comp, hm, Preadditive.comp_add, hf, hg]
  smul_mem' r f hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    rw [doubleDual_map_smul, Linear.comp_smul, Linear.smul_comp, hf]

instance : Preadditive (SphericalCover δ) where
  homGroup A B := inferInstanceAs (AddCommGroup (homSubmodule A B))
  add_comp _ _ _ f g k := Subtype.ext (Preadditive.add_comp _ _ _ f.1 g.1 k.1)
  comp_add _ _ _ f g k := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 k.1)

instance : Linear ℂ (SphericalCover δ) where
  homModule A B := inferInstanceAs (Module ℂ (homSubmodule A B))
  smul_comp _ _ _ r f g := Subtype.ext (Linear.smul_comp _ _ _ r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Linear.comp_smul _ _ _ f.1 r g.1)

instance : (forget δ).ReflectsIsomorphisms where
  reflects f hf := by
    let : IsIso f.1 := hf
    exact (isoMk (asIso f.1) f.2).isIso_hom

instance : (forget δ).Additive where map_add := by intros; rfl
instance : (forget δ).Linear ℂ where map_smul := by intros; rfl

instance (X Y : SphericalCover δ) [FiniteDimensional ℂ (X.obj ⟶ Y.obj)] :
    FiniteDimensional ℂ (X ⟶ Y) := by
  let : FiniteDimensional ℂ ((forget δ).obj X ⟶ (forget δ).obj Y) := inferInstanceAs (FiniteDimensional ℂ (X.obj ⟶ Y.obj))
  exact FiniteDimensional.of_injective ((forget δ).mapLinearMap ℂ) (forget δ).map_injective

end Linear

section Diagram
variable {C : Type*} [Category* C]

/-- Evaluating a two-object discrete diagram is an equivalence with pairs. -/
def diagramPair : (Discrete Bool ⥤ C) ⥤ C × C where
  obj F := (F.obj ⟨true⟩, F.obj ⟨false⟩)
  map f := (f.app ⟨true⟩, f.app ⟨false⟩)

instance : (diagramPair (C := C)).Full where
  map_surjective {A B} f :=
    ⟨Discrete.natTrans (fun i => by rcases i with ⟨b⟩; cases b; exact f.2; exact f.1), rfl⟩

instance : (diagramPair (C := C)).Faithful where
  map_injective {A B f g} h := by
    ext i
    rcases i with ⟨b⟩
    cases b
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h

instance : (diagramPair (C := C)).EssSurj where
  mem_essImage P := ⟨Discrete.functor (fun b => cond b P.1 P.2), ⟨Iso.refl P⟩⟩

instance : (diagramPair (C := C)).IsEquivalence := {}

end Diagram

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C] [RightRigidCategory C]
  (j : 𝟭 C ≅ doubleDual C)

/-- The diagram model gives an abelian category with the same two signs. -/
def diagramEquivalence : (Discrete Bool ⥤ C) ≌ SphericalCover (fourthSquare j) :=
  (diagramPair (C := C)).asEquivalence.trans (pairEquivalence j)

instance : (forget (fourthSquare j)).PreservesMonomorphisms := by
  let E := diagramEquivalence j
  let : (E.functor ⋙ forget (fourthSquare j)).PreservesMonomorphisms :=
    ⟨fun f _ => by change Mono (biprod.map (f.app ⟨true⟩) (f.app ⟨false⟩)); infer_instance⟩
  exact Functor.PreservesMonomorphisms.of_iso (E.invFunIdAssoc (forget (fourthSquare j)))

instance : (forget (fourthSquare j)).PreservesEpimorphisms := by
  let E := diagramEquivalence j
  let : (E.functor ⋙ forget (fourthSquare j)).PreservesEpimorphisms :=
    ⟨fun f _ => by change Epi (biprod.map (f.app ⟨true⟩) (f.app ⟨false⟩)); infer_instance⟩
  exact Functor.PreservesEpimorphisms.of_iso (E.invFunIdAssoc (forget (fourthSquare j)))

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Transport of the abelian structure along the diagram equivalence, compatible
with the concrete linear structure on intertwining maps. -/
@[instance_reducible] def coverAbelian : Abelian (SphericalCover (fourthSquare j)) := by
  let E := diagramEquivalence j
  let : HasFiniteProducts (SphericalCover (fourthSquare j)) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence E.inverse⟩
  exact abelianOfEquivalence E.inverse

end CatLib.SphericalCover
