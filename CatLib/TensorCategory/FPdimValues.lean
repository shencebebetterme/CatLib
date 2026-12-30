/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Dimension.FrobeniusPerron
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.Grothendieck.Fusion
public import CatLib.TensorCategory.FrobeniusPerron
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses

@[expose] public section
open CatLib
/-! # Frobenius–Perron dimensions: basic properties and values -/

namespace CatLib.TensorCategory

namespace FrobeniusPerron

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u v' u' w'

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- The Frobenius–Perron dimension of an object is non-negative. -/
theorem FPdim_nonneg (X : C) : 0 ≤ FPdim X :=
  ZPlusRingB.perronEigenvalue_nonneg _

/-- Isomorphic objects have the same Frobenius–Perron dimension. -/
theorem FPdim_eq_of_iso {X Y : C} (e : X ≅ Y) : FPdim X = FPdim Y :=
  GrothendieckRing.perronEigenvalue_mk_eq_of_iso e

/-- A zero object has Frobenius–Perron dimension `0`. -/
theorem FPdim_of_isZero {X : C} (h : IsZero X) : FPdim X = 0 :=
  GrothendieckRing.perronEigenvalue_mk_of_isZero h

end ZeroMorphisms

section Rep

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G] [NeZero (Nat.card G : k)]

/-- The Frobenius–Perron dimension of a representation of a finite group whose order is
invertible in `k` is its dimension. -/
theorem FPdim_fdRep (V : FDRep k G) : FPdim V = finrank k V :=
  GrothendieckRing.perronEigenvalue_mk_fdRep V

end Rep

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsFusion k C]

include k

/-- **Multiplicativity.** In a fusion category, `FPdim (X ⊗ Y) = FPdim X * FPdim Y`. -/
theorem FPdim_tensor (X Y : C) : FPdim (X ⊗ Y) = FPdim X * FPdim Y :=
  GrothendieckRing.perronEigenvalue_mk_tensor_of_isFusion k X Y

/-- In a fusion category the unit object has Frobenius–Perron dimension `1`. -/
theorem FPdim_unit : FPdim (𝟙_ C) = 1 :=
  GrothendieckRing.perronEigenvalue_mk_unit_of_isFusion k

/-- **Additivity.** In a fusion category, `FPdim` is additive on short exact sequences. -/
theorem FPdim_shortExact {T : ShortComplex C} (hT : T.ShortExact) :
    FPdim T.X₂ = FPdim T.X₁ + FPdim T.X₃ :=
  GrothendieckRing.perronEigenvalue_mk_shortExact_of_isFusion k hT

/-- In a fusion category a non-zero object has Frobenius–Perron dimension at least `1`. -/
theorem one_le_FPdim (X : C) (hX : ¬ IsZero X) : 1 ≤ FPdim X :=
  GrothendieckRing.one_le_perronEigenvalue_mk_of_isFusion k X hX

/-- **The Frobenius–Perron dimension is a character**: in a fusion category it is the
restriction to classes of objects of a ring homomorphism from the Grothendieck ring to the
reals. -/
theorem exists_ringHom_eq_FPdim :
    ∃ χ : GrothendieckRing C →+* ℝ, ∀ X : C, χ (GrothendieckRing.of X) = FPdim X :=
  GrothendieckRing.exists_ringHom_eq_perronEigenvalue_mk_of_isFusion k

/-- **Uniqueness of the dimension character.** In a fusion category, a ring homomorphism from
the Grothendieck ring to the reals that is non-negative on the classes of the simple objects
is the Frobenius–Perron dimension. -/
theorem FPdim_eq_of_ringHom_nonneg (χ : GrothendieckRing C →+* ℝ)
    (hχ : ∀ X : C, Simple X → 0 ≤ χ (GrothendieckRing.of X)) (X : C) :
    FPdim X = χ (GrothendieckRing.of X) :=
  GrothendieckRing.perronEigenvalue_mk_eq_of_ringHom_nonneg k χ hχ X

/-- **Invertible objects are the objects of dimension one.** In a fusion category an object is
invertible exactly when its Frobenius–Perron dimension is `1`. -/
theorem isInvertible_iff_FPdim_eq_one (X : C) : CatLib.IsTensorInvertible X ↔ FPdim X = 1 := by
  rw [isTensorInvertible_iff_exists_exactPairing]
  constructor
  · rintro ⟨Y, p, -, hη⟩
    exact GrothendieckRing.perronEigenvalue_mk_eq_one_of_isIso_coevaluation k X Y
  · exact GrothendieckRing.exists_exactPairing_isIso_of_perronEigenvalue_mk_eq_one k X

/-- A fusion category is pointed exactly when all its simple objects have Frobenius–Perron
dimension `1`. -/
theorem isPointed_iff_forall_simple_FPdim_eq_one :
    CatLib.IsPointedTensorCategory (C := C) ↔ ∀ X : C, Simple X → FPdim X = 1 :=
  forall₂_congr fun X _ => isInvertible_iff_FPdim_eq_one k X

/-- A fusion category is pointed exactly when its Frobenius–Perron dimension is its rank. -/
theorem isPointed_iff_FPdimCat_eq_rank [IsAlgClosed k] : CatLib.IsPointedTensorCategory (C := C) ↔ fusionGlobalFPDim (C := C) k = simpleRank C :=
  (isPointed_iff_forall_simple_FPdim_eq_one k).trans
    (GrothendieckRing.forall_simple_perronEigenvalue_mk_eq_one_iff k)

end Fusion

section Functor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsFusion k C] (k' : Type w') [Field k'] {D : Type u'} [Category.{v'} D]
  [Preadditive D] [Linear k' D] [MonoidalCategory D] [AdmitsFusion k' D]

include k k'

/-- A functor exact on short exact sequences which preserves tensor
products and the unit up to objectwise isomorphism preserves Perron
dimensions. This does not require coherence, linearity, or any relation
between the ground fields. -/
theorem FPdim_map_of_iso (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (ex : ∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact)
    (tensor : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (unit : 𝟙_ D ≅ F.obj (𝟙_ C)) (X : C) :
    FPdim (F.obj X) = FPdim X := by
  obtain ⟨χ, hχ⟩ := exists_ringHom_eq_FPdim k' (C := D)
  let f := GrothendieckRing.mapOfIso F ex tensor unit
  have h := FPdim_eq_of_ringHom_nonneg k (χ.comp f) (fun Y _ => by
    rw [RingHom.comp_apply, show f (GrothendieckRing.of Y) = _ from
      GrothendieckRing.mapOfIso_of F ex tensor unit Y, hχ]
    exact FPdim_nonneg _) X
  simpa only [RingHom.comp_apply, f, GrothendieckRing.mapOfIso_of, hχ] using h.symm

/-- **Exact monoidal functors preserve Frobenius–Perron dimensions.** For a monoidal functor
`F` between fusion categories that preserves zero morphisms, finite limits and finite colimits,
`FPdim (F.obj X) = FPdim X`: the dimension of the target composed with `F` is a character of
the Grothendieck ring of the source that is non-negative on simple objects. -/
theorem FPdim_map_obj (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : C) :
    FPdim (F.obj X) = FPdim X :=
  FPdim_map_of_iso k k' F (fun _ h => h.map_of_exact F)
    (Functor.Monoidal.μIso F) (Functor.Monoidal.εIso F) X

end Functor

end FrobeniusPerron

end CatLib.TensorCategory

namespace CatLib
open CategoryTheory MonoidalCategory

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

/-- The FP dimension of the tensor unit is one over any ground field. -/
theorem fusionFPDim_unit : fusionFPDim k (𝟙_ C) = 1 := by
  let := AdmitsFusion.ofExisting k C
  exact TensorCategory.FrobeniusPerron.FPdim_unit k

/-- The unit has dimension one in the bundled category interface. -/
@[simp] theorem FusionCategory.fpDim_unit (k : Type*) [Field k] [IsAlgClosed k] (C : Type*)
    [Category* C] [FusionCategory k C] : FusionCategory.fpDim k (𝟙_ C) = 1 :=
  fusionFPDim_unit k

end CatLib
