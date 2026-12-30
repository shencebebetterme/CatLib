/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:30:21 +08:00
-/
module

public import CatLib.Algebra.BoolSign
public import CatLib.TensorCategory.Sphericalization.SphericalCoverAbelian
public import CatLib.TensorCategory.Pivotal.SimpleDimension

/-! # Simple objects of the spherical cover

An involution on a simple lift is either the identity or its negative. The
two choices give distinct simple lifts of each simple object downstairs.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.SphericalCover.Signs

set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] (j : 𝟭 C ≅ doubleDual C)

def signScalar (b : Bool) : k := BoolSign.oriented b 1

/-- A simple downstairs can be lifted with either choice of sign. -/
def uniform (b : Bool) (X : C) : SphericalCover (fourthSquare j) :=
  ofInvolution j X (signScalar k b • 𝟙 X) (by cases b <;> simp [signScalar])

@[simp] theorem uniform_involution (b : Bool) (X : C) :
    involution j (uniform k j b X) = signScalar k b • 𝟙 X := ofInvolution_involution ..

theorem uniform_component (b : Bool) (X : C) :
    (uniform k j b X).lift.1.hom = signScalar k b • j.hom.app X := by
  rw [← involution_lift j, uniform_involution]
  exact (Linear.smul_comp ..).trans (congrArg _ (Category.id_comp _))

/-- Each of the two signs gives a fully faithful copy of the underlying category. -/
def uniformFunctor (b : Bool) : C ⥤ SphericalCover (fourthSquare j) where
  obj := uniform k j b
  map {X Y} f := ⟨f, (hom_iff j (X := uniform k j b X) (Y := uniform k j b Y) f).mpr (by
    rw [uniform_involution, uniform_involution, Linear.comp_smul, Linear.smul_comp]
    change signScalar k b • (f ≫ 𝟙 Y) = signScalar k b • (𝟙 X ≫ f)
    rw [Category.comp_id, Category.id_comp])⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (b : Bool) : (uniformFunctor k j b).Faithful where
  map_injective h := congrArg Subtype.val h

instance (b : Bool) : (uniformFunctor k j b).Full where
  map_surjective f := ⟨f.1, Subtype.ext rfl⟩

instance (b : Bool) : (uniformFunctor k j b).PreservesMonomorphisms where
  preserves f _ := (forget _).mono_of_mono_map (show Mono f from inferInstance)

variable [Abelian (SphericalCover (fourthSquare j))] [(forget (fourthSquare j)).Additive]
  [(forget (fourthSquare j)).PreservesMonomorphisms]

instance (b : Bool) : (uniformFunctor k j b).PreservesZeroMorphisms where
  map_zero X Y := (forget _).map_injective (by
    change (0 : X ⟶ Y) = (forget (fourthSquare j)).map (0 : uniform k j b X ⟶ uniform k j b Y)
    rw [Functor.map_zero])

instance (b : Bool) : (uniformFunctor k j b).Additive where
  map_add := (forget (fourthSquare j)).map_injective (by rw [(forget (fourthSquare j)).map_add]; rfl)

instance uniform_simple (b : Bool) (X : C) [Simple X] : Simple (uniform k j b X) :=
  @Functor.simple_of_simple_obj _ _ _ _ _ _ (forget (fourthSquare j)) _ _ _ _ _ (inferInstanceAs (Simple X))

omit [(forget (fourthSquare j)).PreservesMonomorphisms] in
/-- A simple lift has a single sign because the product of its two signed
involution factors is zero. -/
theorem exists_uniform_iso (A : SphericalCover (fourthSquare j)) [Simple A] :
    ∃ b : Bool, Nonempty (A ≅ uniform k j b A.obj) := by
  let F := forget (fourthSquare j)
  let t : A ⟶ A := ⟨involution j A,(hom_iff j _).mpr rfl⟩
  have tt : t ≫ t = 𝟙 A := Subtype.ext (involution_sq j A)
  have ht : t = 𝟙 A ∨ t = -𝟙 A := by
    by_cases eq : t = 𝟙 A
    · exact Or.inl eq
    · right
      have nz : t - 𝟙 A ≠ 0 := sub_ne_zero.mpr eq
      have := epi_of_nonzero_to_simple nz
      apply eq_neg_of_add_eq_zero_left
      apply (cancel_epi (t - 𝟙 A)).mp
      simp [Preadditive.sub_comp,Preadditive.comp_add,tt]
  have chooseSign (b : Bool) (hb : involution j A = signScalar k b • 𝟙 A.obj) :
      Nonempty (A ≅ uniform k j b A.obj) := ⟨isoMk (Iso.refl _) ((hom_iff j _).mpr
        (by rw [uniform_involution,hb]; simp))⟩
  rcases ht with pos | neg
  · refine ⟨false,chooseSign false ?_⟩
    have eq := congrArg F.map pos
    rw [F.map_id] at eq
    change involution j A = 𝟙 A.obj at eq
    simpa [signScalar] using eq
  · refine ⟨true,chooseSign true ?_⟩
    have eq := congrArg F.map neg
    rw [F.map_neg,F.map_id] at eq
    change involution j A = -𝟙 A.obj at eq
    simpa [signScalar] using eq

include k in
omit [(forget (fourthSquare j)).PreservesMonomorphisms] in
/-- Forgetting a simple of the cover gives a simple of the base. -/
theorem simple_underlying (A : SphericalCover (fourthSquare j)) [Simple A] : Simple A.obj := by
  obtain ⟨b,⟨e⟩⟩ := exists_uniform_iso k j A
  have : Simple ((uniformFunctor k j b).obj A.obj) := Simple.of_iso e.symm
  exact (uniformFunctor k j b).simple_of_simple_obj _

variable [NeZero (2 : k)]

/-- Signed base simples label the entire cover. -/
def signedSimpleEquiv : (Bool × SimpleClass C) ≃ SimpleClass (SphericalCover (fourthSquare j)) := by
  apply Equiv.ofBijective (fun p => SimpleClass.of (uniform k j p.1 p.2.rep))
  constructor
  · rintro ⟨b,i⟩ ⟨c,l⟩ he
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp he
    let f : i.rep ≅ l.rep := (forget _).mapIso e
    have hc : signScalar k c • f.hom = signScalar k b • f.hom := by
      have hc := (hom_iff j _).mp e.hom.2
      rw [uniform_involution, uniform_involution, Linear.comp_smul, Linear.smul_comp] at hc
      change signScalar k c • (f.hom ≫ 𝟙 l.rep) = signScalar k b • ((𝟙 i.rep) ≫ f.hom) at hc
      simpa using hc
    have ne : f.hom ≠ 0 := by
      intro z
      exact id_nonzero i.rep (by simpa [z] using f.hom_inv_id.symm)
    have scalar := smul_left_injective k ne hc
    have distinct : (1 : k) ≠ -1 := by
      intro h
      exact (NeZero.ne (2 : k)) (by linear_combination h)
    have bc : b = c := by
      cases b <;> cases c
      · rfl
      · exact False.elim (distinct scalar.symm)
      · exact False.elim (distinct scalar)
      · rfl
    have ik : i = l := by
      simpa using (SimpleClass.of_eq_iff.mpr ⟨f⟩ : SimpleClass.of i.rep = .of l.rep)
    exact Prod.ext bc ik
  · intro i
    obtain ⟨b,⟨e⟩⟩ := exists_uniform_iso k j i.rep
    have := simple_underlying k j i.rep
    let l := SimpleClass.of i.rep.obj
    have : Simple ((uniformFunctor k j b).obj l.rep) := uniform_simple k j b l.rep
    exact ⟨⟨b,l⟩,(SimpleClass.of_eq_iff.mpr ⟨(uniformFunctor k j b).mapIso
      (SimpleClass.repOfIso i.rep.obj) ≪≫ e.symm⟩).trans i.of_rep⟩

/-- A representative at a signed label is isomorphic to its defining lift. -/
def signedRepIso (b : Bool) (i : SimpleClass C) :
    (signedSimpleEquiv k j (b,i)).rep ≅ uniform k j b i.rep :=
  SimpleClass.repOfIso (uniform k j b i.rep)

end CatLib.SphericalCover.Signs
