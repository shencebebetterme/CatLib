/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.GradedVec.Line
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-! # Homogeneous bases and finite length for graded vector spaces -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CatLib.GradedVec

universe u

variable (k : Type u) [Field k] {G : Type u}

/-- A family of homogeneous linear maps is determined by the finite support of its domain. -/
theorem hom_finite (X Y : GradedVec k G) : Module.Finite k (X ⟶ Y) := by
  let S := support k G X.obj
  have : Finite S := X.property.1
  let restrict : (X ⟶ Y) →ₗ[k] ((g : S) → X.obj.obj ⟨g.1⟩ ⟶ Y.obj.obj ⟨g.1⟩) :=
    { toFun := fun f g ↦ f.hom.app ⟨g.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have homFinite (g : S) : Module.Finite k (X.obj.obj ⟨g.1⟩ ⟶ Y.obj.obj ⟨g.1⟩) :=
    Module.Finite.equiv ModuleCat.homLinearEquiv.symm
  apply FiniteDimensional.of_injective restrict
  intro f h eq
  apply (IsFinite k G).ι.map_injective
  apply NatTrans.ext
  funext ⟨g⟩
  by_cases hg : g ∈ S
  · exact congrFun eq ⟨g, hg⟩
  · have : Subsingleton (X.obj.obj ⟨g⟩) := not_nontrivial_iff_subsingleton.mp hg
    ext x
    have hx : x = 0 := @Subsingleton.elim _ this _ _
    simp [hx]

/-- Every graded vector space is projective: a degree-preserving map lifts independently
in each degree through a surjection. -/
instance projective (X : GradedVec k G) : Projective X where
  factors {Y Z} f p _ := by
    have epi (g : G) : Epi ((eval k g).map p) := (eval k g).map_epi p
    have proj (g : G) : Projective ((eval k g).obj X) :=
      ModuleCat.projective_of_free (Module.finBasis k (X.obj.obj ⟨g⟩))
    let lift (g : G) := Projective.factorThru ((eval k g).map f) ((eval k g).map p)
    refine ⟨ObjectProperty.homMk (Discrete.natTrans fun i ↦ lift i.as), ?_⟩
    apply (IsFinite k G).ι.map_injective
    apply NatTrans.ext
    funext ⟨g⟩
    exact Projective.factorThru_comp _ _

/-- The homogeneous basis labels of `X`: a degree and a basis index in that degree. -/
abbrev BasisIndex (X : GradedVec k G) := Σ g : G, Fin (Module.finrank k (X.obj.obj ⟨g⟩))

instance (X : GradedVec k G) : Finite (BasisIndex k X) := by
  let S := support k G X.obj
  have : Finite S := X.property.1
  let includeLabel (i : BasisIndex k X) : Σ g : S, Fin (Module.finrank k (X.obj.obj ⟨g.1⟩)) :=
    ⟨⟨i.1, Module.nontrivial_of_finrank_pos (Nat.zero_lt_of_lt i.2.isLt)⟩, i.2⟩
  apply Finite.of_injective includeLabel
  intro i j h
  exact congrArg (fun t ↦ (⟨t.1.1, t.2⟩ : BasisIndex k X)) h

/-- Restricting the homogeneous basis labels to degree `g` gives precisely a basis
of the ordinary vector space in that degree. -/
def fiberIndex {ι : Type*} (X : GradedVec k G) (e : ι ≃ BasisIndex k X) (g : G) :
    (Σ i : ι, PLift ((e i).1 = g)) ≃ Fin (Module.finrank k (X.obj.obj ⟨g⟩)) :=
  (Equiv.sigmaCongrLeft (β := fun t : BasisIndex k X ↦ PLift (t.1 = g)) e).trans
    { toFun := fun ⟨⟨_, a⟩, ⟨h⟩⟩ ↦ h ▸ a
      invFun := fun a ↦ ⟨⟨g, a⟩, ⟨rfl⟩⟩
      left_inv := by rintro ⟨⟨i, a⟩, ⟨rfl⟩⟩; rfl
      right_inv := fun _ ↦ rfl }

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A homogeneous basis gives an isomorphism from `X` to the biproduct of its
one-dimensional homogeneous summands. -/
def homogeneousBasisIso {n : ℕ} (X : GradedVec k G) (e : Fin n ≃ BasisIndex k X) :
    X ≅ ⨁ fun i ↦ line k (e i).1 := by
  let L (i : Fin n) := line k (e i).1
  apply ObjectProperty.isoMk
  apply Discrete.natIso
  rintro ⟨g⟩
  let coordinates := (Module.finBasis k (X.obj.obj ⟨g⟩)).equivFun ≪≫ₗ
    LinearEquiv.piCongrLeft' k (fun _ ↦ k) (fiberIndex k X e g).symm ≪≫ₗ
    LinearEquiv.piCurry k (fun (i : Fin n) (_ : PLift ((e i).1 = g)) ↦ k)
  exact coordinates.toModuleIso ≪≫ (ModuleCat.biproductIsoPi ((eval k g).obj ∘ L)).symm ≪≫
    ((eval k g).mapBiproduct L).symm

/-- Every finite-dimensional graded vector space is a finite direct sum of homogeneous lines. -/
theorem semisimple (X : GradedVec k G) : IsFiniteSemisimple X := by
  let := Fintype.ofFinite (BasisIndex k X)
  let e := (Fintype.equivFin (BasisIndex k X)).symm
  exact ⟨_, fun i ↦ line k (e i).1, fun _ ↦ inferInstance, ⟨homogeneousBasisIso k X e⟩⟩

/-- Every simple graded vector space is isomorphic to a line in one degree. -/
theorem line_iso_simple (X : GradedVec k G) [Simple X] : ∃ g : G, Nonempty (line k g ≅ X) := by
  classical
  let := Fintype.ofFinite (BasisIndex k X)
  let e := (Fintype.equivFin (BasisIndex k X)).symm
  let b := homogeneousBasisIso k X e
  let L (i : Fin _) := line k (e i).1
  by_cases empty : IsEmpty (BasisIndex k X)
  · have : IsEmpty (Fin (Fintype.card (BasisIndex k X))) := e.isEmpty
    have h : 𝟙 (⨁ L) = 0 := biproduct.hom_ext _ _ fun i ↦ isEmptyElim i
    apply (id_nonzero X ?_).elim
    calc 𝟙 X = b.hom ≫ b.inv := b.hom_inv_id.symm
         _ = b.hom ≫ 𝟙 (⨁ L) ≫ b.inv := by rw [Category.id_comp]
         _ = 0 := by rw [h, zero_comp, comp_zero]
  · obtain ⟨j⟩ := not_isEmpty_iff.mp empty
    let i := e.symm j
    let inclusion := biproduct.ι L i ≫ b.inv
    have hi : inclusion ≠ 0 := by
      intro h
      exact id_nonzero (L i) (by simpa [inclusion] using congrArg (· ≫ b.hom ≫ biproduct.π L i) h)
    have := isIso_of_hom_simple hi
    exact ⟨_, ⟨asIso inclusion⟩⟩

/-- Simple isomorphism classes of graded vector spaces are indexed by their degree. -/
def simpleClassEquiv : G ≃ SimpleClass (GradedVec k G) := by
  apply Equiv.ofBijective (fun g : G ↦ SimpleClass.of (line k g))
  constructor
  · intro g h eq
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp eq
    by_contra different
    let atDegree := (lineSelf k g).symm ≪≫ (eval k g).mapIso e
    have := line_off k (Ne.symm different)
    have : Subsingleton k := atDegree.toLinearEquiv.injective.subsingleton
    exact zero_ne_one (Subsingleton.elim (0 : k) 1)
  · intro i
    obtain ⟨g, hg⟩ := line_iso_simple k i.rep
    exact ⟨g, (SimpleClass.of_eq_iff.mpr hg).trans i.of_rep⟩

/-- Example 1.5.9. Reindexing the simple classes by their degrees identifies the Grothendieck
group with the free abelian group of finitely supported integer multiplicities on `G`. -/
def grothendieckGroupEquiv : GrothendieckGroup (GradedVec k G) ≃+ (G →₀ ℤ) :=
  Finsupp.domCongr (simpleClassEquiv k).symm

/-- Finitely many grading degrees give finitely many simple isomorphism classes. -/
instance finite_simpleClasses [Finite G] : Finite (SimpleClass (GradedVec k G)) :=
  Finite.of_equiv G (simpleClassEquiv k)

/-- Even for infinitely many grading degrees, a finite-dimensional graded object
has finite length and all spaces of degree-preserving maps are finite-dimensional. -/
instance locallyFinite : LocallyFinite k (GradedVec k G) where
  hom_finite := hom_finite k
  finite_length X := (semisimple k X).hasFiniteLength

/-- For a finite set of degrees, graded spaces form a finite abelian category. -/
instance finiteAbelian [Finite G] : FiniteAbelianCategory k (GradedVec k G) :=
  FiniteAbelianCategory.ofSemisimple k _ (semisimple k)

end CatLib.GradedVec
