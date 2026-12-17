/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 17:54:37 +08:00
-/
module

public import CatLib.Models.GradedVec.Finiteness
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition
import CatLib.CategoryTheory.Abelian.SubquotientImageFiniteness
import CatLib.CategoryTheory.Semisimple.Multiplicity

/-! # Multiplicity spaces in a split semisimple category

Choosing representatives of the simple classes identifies a split semisimple
linear category with finite-dimensional vector spaces graded by those classes.
The set of labels may be infinite, as in EGNO 4.10.3. Each object has finite
support because its simple subobjects occur among its composition factors.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CatLib
attribute [local instance] Abelian.hasFiniteBiproducts

section LocalFiniteness

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]

/-- By Schur's lemma, Hom between split simples has dimension zero or one. -/
private theorem hom_finite_of_split_simples (split : IsSplit k C)
    (X Y : C) [Simple X] [Simple Y] : Module.Finite k (X ⟶ Y) := by
  by_cases h : Nontrivial (X ⟶ Y)
  · obtain ⟨f, hf⟩ := exists_ne (0 : X ⟶ Y)
    have := isIso_of_hom_simple hf
    let e := (AlgEquiv.ofBijective (Algebra.ofId k (End X)) (split X)).toLinearEquiv
    exact Module.Finite.equiv (e ≪≫ₗ End.linearEquiv ≪≫ₗ Linear.homCongr k (Iso.refl X) (asIso f))
  · have := not_nontrivial_iff_subsingleton.mp h
    infer_instance

/-- Finite direct sums of split simples have finite-dimensional Hom spaces
and finite length, with no bound on the number of simple classes. -/
theorem LocallyFinite.of_split_semisimple (split : IsSplit k C)
    (ss : ∀ X : C, IsFiniteSemisimple X) : LocallyFinite k C where
  finite_length X := (ss X).hasFiniteLength
  hom_finite X Y := by
    obtain ⟨n, V, hV, ⟨e⟩⟩ := ss X
    obtain ⟨m, W, hW, ⟨d⟩⟩ := ss Y
    have (i : Fin n) (j : Fin m) : Module.Finite k (V i ⟶ W j) :=
      hom_finite_of_split_simples k split _ _
    have (i : Fin n) : Module.Finite k (V i ⟶ ⨁ W) :=
      Module.Finite.equiv (homBiproductLinearEquiv k (V i) W).symm
    exact Module.Finite.equiv ((Linear.homCongr k e d ≪≫ₗ
      biproductHomLinearEquiv k V (⨁ W)).symm)

end LocalFiniteness

namespace SimpleClass
universe u
variable {k I : Type u} [Field k] {C : Type*} [Category.{u} C]
  [Abelian C] [Linear k C] [LocallyFinite k C] (e : I ≃ SimpleClass C)

include k in
/-- Only finitely many simple representatives have a nonzero map to `X`.
This holds for every object of a locally finite category, even before
assuming semisimplicity. -/
theorem finite_multiplicity_support (X : C) : {i : I | Nontrivial ((e i).rep ⟶ X)}.Finite := by
  classical
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  apply (s.factors.toFinset.finite_toSet.preimage e.injective.injOn).subset
  intro i hi
  have := (show Nontrivial ((e i).rep ⟶ X) from hi)
  obtain ⟨f, hf⟩ := exists_ne (0 : (e i).rep ⟶ X)
  have sub : IsSubquotientOf (e i).rep X :=
    ⟨_, f, 𝟙 _, mono_of_nonzero_from_simple hf, inferInstance⟩
  change e i ∈ s.factors.toFinset
  simpa using s.mem_factors_of_subquotient k sub

/-- The `i`-th homogeneous piece of `X` is its multiplicity space `Hom(Sᵢ,X)`. -/
def multiplicities : C ⥤ GradedVec k I where
  obj X := ⟨Discrete.functor (fun i => ModuleCat.of k ((e i).rep ⟶ X)),
    finite_multiplicity_support (k := k) e X, fun i => inferInstanceAs (Module.Finite k ((e i).rep ⟶ X))⟩
  map f := ObjectProperty.homMk (Discrete.natTrans fun i => ModuleCat.ofHom (Linear.rightComp k (e i.as).rep f))
  map_comp f g := by
    ext i a
    exact Category.assoc _ f g |>.symm

instance : (multiplicities (k := k) e).Additive where
  map_add {X Y} {f g} := by ext i a; exact Preadditive.comp_add _ _ _ _ _ _

instance : (multiplicities (k := k) e).Linear k where
  map_smul f r := by ext i a; exact Linear.comp_smul _ _ _ _ _ _

variable (split : IsSplit k C)

/-- Scalar multiples of the identity identify the field with the endomorphisms of a split simple. -/
def endScalars (i : I) : k ≃ₗ[k] ((e i).rep ⟶ (e i).rep) :=
  (AlgEquiv.ofBijective (Algebra.ofId k (End (e i).rep)) (split _)).toLinearEquiv ≪≫ₗ End.linearEquiv

/-- Under multiplicities the `i`-th simple representative maps to its homogeneous line. -/
def multiplicitiesRepIso (i : I) : (multiplicities (k := k) e).obj (e i).rep ≅ GradedVec.line k i := by
  apply ObjectProperty.isoMk
  apply Discrete.natIso
  rintro ⟨j⟩
  by_cases eq : i = j
  · subst j
    exact (endScalars e split i).symm.toModuleIso ≪≫ (GradedVec.lineSelf k i).symm
  · have : Subsingleton ((e j).rep ⟶ (e i).rep) := by
      apply subsingleton_of_forall_eq (0 : (e j).rep ⟶ (e i).rep)
      intro f
      by_contra hn
      exact eq (e.injective (eq_of_nonzero_to_iso_rep (Iso.refl _) f hn)).symm
    have := GradedVec.line_off k eq
    exact (LinearEquiv.ofSubsingleton (R := k) ((e j).rep ⟶ (e i).rep)
      ((GradedVec.eval k j).obj (GradedVec.line k i))).toModuleIso

variable (ss : ∀ X : C, IsFiniteSemisimple X)

include ss in
/-- A finite decomposition can use a prescribed numbering of the simple representatives. -/
theorem exists_numbered_decomposition (X : C) :
    ∃ (n : ℕ) (v : Fin n → I), Nonempty (X ≅ ⨁ fun i => (e (v i)).rep) := by
  obtain ⟨n, V, hV, ⟨iso⟩⟩ := ss X
  let (i : Fin n) : Simple (V i) := hV i
  let v (i : Fin n) := e.symm (SimpleClass.of (V i))
  have eq (i : Fin n) : e (v i) = SimpleClass.of (V i) := e.apply_symm_apply _
  exact ⟨n, v, ⟨iso ≪≫ biproduct.mapIso fun i =>
    (repOfIso (V i)).symm ≪≫ eqToIso (congrArg SimpleClass.rep (eq i).symm)⟩⟩

include split in
private theorem map_surjective_rep (i : I) (Y : C) :
    Function.Surjective ((multiplicities (k := k) e).map (X := (e i).rep) (Y := Y)) := by
  intro g
  let action (j : I) : ((e j).rep ⟶ (e i).rep) →ₗ[k] ((e j).rep ⟶ Y) :=
    ((GradedVec.eval k j).map g).hom
  refine ⟨action i (𝟙 _), ?_⟩
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext ⟨j⟩
  ext a
  change ((e j).rep ⟶ (e i).rep) at a
  change a ≫ action i (𝟙 _) = action j a
  by_cases ha : a = 0
  · simp [ha]
  have eq : j = i := e.injective (eq_of_nonzero_to_iso_rep (Iso.refl _) a ha)
  subst j
  obtain ⟨r, hr⟩ := (endScalars e split i).surjective a
  change (algebraMap k (End (e i).rep) r).asHom = a at hr
  rw [← hr, Algebra.algebraMap_eq_smul_one]
  change (r • 𝟙 _) ≫ _ = action i (r • 𝟙 _)
  simp

include split ss in
/-- All graded maps between multiplicity spaces arise by postcomposition with a unique morphism. -/
theorem multiplicities_bijective (X Y : C) :
    Function.Bijective ((multiplicities (k := k) e).map (X := X) (Y := Y)) := by
  let F := multiplicities (k := k) e
  obtain ⟨n, v, ⟨q⟩⟩ := exists_numbered_decomposition e ss X
  let V (i : Fin n) := (e (v i)).rep
  constructor
  · intro f g eq
    apply (cancel_epi q.inv).mp
    apply biproduct.hom_ext'
    intro i
    exact (Category.assoc _ _ _).symm.trans <| Eq.trans
      (congrArg (fun t : F.obj X ⟶ F.obj Y =>
        ((GradedVec.eval k (v i)).map t).hom (biproduct.ι V i ≫ q.inv)) eq) (Category.assoc _ _ _)
  · intro g
    choose b hb using fun i => map_surjective_rep e split (v i) Y (F.map (biproduct.ι V i ≫ q.inv) ≫ g)
    refine ⟨q.hom ≫ biproduct.desc b, ?_⟩
    let t := F.mapIso q ≪≫ F.mapBiproduct V
    apply (cancel_epi t.inv).mp
    apply biproduct.hom_ext'
    intro i
    have hi : biproduct.ι _ i ≫ t.inv = F.map (biproduct.ι V i ≫ q.inv) := by
      change biproduct.ι _ i ≫ F.biproductComparison' V ≫ F.map q.inv = _
      rw [← Category.assoc, F.ι_biproductComparison', F.map_comp]
    change biproduct.ι _ i ≫ t.inv ≫ F.map _ = _
    rw [← Category.assoc (biproduct.ι _ i) t.inv, hi, ← F.map_comp,
      ← Category.assoc (biproduct.ι _ i) t.inv, hi, ← hb i]
    simp [Category.assoc, F]

/-- Numbered multiplicity spaces give a linear equivalence to graded spaces. -/
def gradedEquivalence : C ≌ GradedVec k I := by
  let F := multiplicities (k := k) e
  let : F.IsEquivalence :=
    { faithful := ⟨fun h => (multiplicities_bijective e split ss _ _).1 h⟩
      full := ⟨(multiplicities_bijective e split ss _ _).2⟩
      essSurj := ⟨fun X => by
        let := Fintype.ofFinite (GradedVec.BasisIndex k X)
        let b := (Fintype.equivFin (GradedVec.BasisIndex k X)).symm
        let V (i : Fin _) := (e (b i).1).rep
        exact ⟨⨁ V, ⟨F.mapBiproduct V ≪≫ biproduct.mapIso (fun i => multiplicitiesRepIso e split (b i).1)
          ≪≫ (GradedVec.homogeneousBasisIso k X b).symm⟩⟩⟩ }
  exact F.asEquivalence

end SimpleClass
end CatLib
