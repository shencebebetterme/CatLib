module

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

namespace CatLib.SphericalCover

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] (j : 𝟭 C ≅ doubleDual C)

def signScalar (b : Bool) : ℂ := if b then -1 else 1

/-- A simple downstairs can be lifted with either choice of sign. -/
def uniform (b : Bool) (X : C) : SphericalCover (fourthSquare j) :=
  ofInvolution j X (signScalar b • 𝟙 X) (by cases b <;> simp [signScalar])

@[simp] theorem uniform_involution (b : Bool) (X : C) :
    involution j (uniform j b X) = signScalar b • 𝟙 X := ofInvolution_involution ..

theorem uniform_component (b : Bool) (X : C) :
    (uniform j b X).lift.1.hom = signScalar b • j.hom.app X := by
  rw [← involution_lift j, uniform_involution]
  exact (Linear.smul_comp ..).trans (congrArg _ (Category.id_comp _))

/-- Each of the two signs gives a fully faithful copy of the underlying category. -/
def uniformFunctor (b : Bool) : C ⥤ SphericalCover (fourthSquare j) where
  obj := uniform j b
  map {X Y} f := ⟨f, (hom_iff j (X := uniform j b X) (Y := uniform j b Y) f).mpr (by
    rw [uniform_involution, uniform_involution, Linear.comp_smul, Linear.smul_comp]
    change signScalar b • (f ≫ 𝟙 Y) = signScalar b • (𝟙 X ≫ f)
    rw [Category.comp_id, Category.id_comp])⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (b : Bool) : (uniformFunctor j b).Faithful where
  map_injective h := congrArg Subtype.val h

instance (b : Bool) : (uniformFunctor j b).Full where
  map_surjective f := ⟨f.1, Subtype.ext rfl⟩

instance (b : Bool) : (uniformFunctor j b).PreservesMonomorphisms where
  preserves f _ := (forget _).mono_of_mono_map (show Mono f from inferInstance)

variable [Abelian (SphericalCover (fourthSquare j))] [(forget (fourthSquare j)).Additive]
  [(forget (fourthSquare j)).PreservesMonomorphisms]

instance (b : Bool) : (uniformFunctor j b).PreservesZeroMorphisms where
  map_zero X Y := (forget _).map_injective (by
    change (0 : X ⟶ Y) = (forget (fourthSquare j)).map (0 : uniform j b X ⟶ uniform j b Y)
    rw [Functor.map_zero])

instance (b : Bool) : (uniformFunctor j b).Additive where
  map_add := (forget (fourthSquare j)).map_injective (by rw [(forget (fourthSquare j)).map_add]; rfl)

instance uniform_simple (b : Bool) (X : C) [Simple X] : Simple (uniform j b X) :=
  @Functor.simple_of_simple_obj _ _ _ _ _ _ (forget (fourthSquare j)) _ _ _ _ _ (inferInstanceAs (Simple X))

omit [(forget (fourthSquare j)).PreservesMonomorphisms] in
/-- A simple lift has a single sign because the product of its two signed
involution factors is zero. -/
theorem exists_uniform_iso (A : SphericalCover (fourthSquare j)) [Simple A] :
    ∃ b : Bool, Nonempty (A ≅ uniform j b A.obj) := by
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
  have chooseSign (b : Bool) (hb : involution j A = signScalar b • 𝟙 A.obj) :
      Nonempty (A ≅ uniform j b A.obj) := ⟨isoMk (Iso.refl _) ((hom_iff j _).mpr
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

omit [(forget (fourthSquare j)).PreservesMonomorphisms] in
/-- Forgetting a simple of the cover gives a simple of the base. -/
theorem simple_underlying (A : SphericalCover (fourthSquare j)) [Simple A] : Simple A.obj := by
  obtain ⟨b,⟨e⟩⟩ := exists_uniform_iso j A
  have : Simple ((uniformFunctor j b).obj A.obj) := Simple.of_iso e.symm
  exact (uniformFunctor j b).simple_of_simple_obj _

/-- Signed base simples label the entire cover. -/
def signedSimpleEquiv : (Bool × SimpleClass C) ≃ SimpleClass (SphericalCover (fourthSquare j)) := by
  apply Equiv.ofBijective (fun p => SimpleClass.of (uniform j p.1 p.2.rep))
  constructor
  · rintro ⟨b,i⟩ ⟨c,k⟩ he
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp he
    let f : i.rep ≅ k.rep := (forget _).mapIso e
    have hc : signScalar c • f.hom = signScalar b • f.hom := by
      have hc := (hom_iff j _).mp e.hom.2
      rw [uniform_involution, uniform_involution, Linear.comp_smul, Linear.smul_comp] at hc
      change signScalar c • (f.hom ≫ 𝟙 k.rep) = signScalar b • ((𝟙 i.rep) ≫ f.hom) at hc
      simpa using hc
    have ne : f.hom ≠ 0 := by
      intro z
      exact id_nonzero i.rep (by simpa [z] using f.hom_inv_id.symm)
    have scalar := smul_left_injective ℂ ne hc
    have bc : b = c := by cases b <;> cases c <;> norm_num [signScalar] at *
    have ik : i = k := by
      simpa using (SimpleClass.of_eq_iff.mpr ⟨f⟩ : SimpleClass.of i.rep = .of k.rep)
    exact Prod.ext bc ik
  · intro i
    obtain ⟨b,⟨e⟩⟩ := exists_uniform_iso j i.rep
    have := simple_underlying j i.rep
    let k := SimpleClass.of i.rep.obj
    have : Simple ((uniformFunctor j b).obj k.rep) := uniform_simple j b k.rep
    exact ⟨⟨b,k⟩,(SimpleClass.of_eq_iff.mpr ⟨(uniformFunctor j b).mapIso
      (SimpleClass.repOfIso i.rep.obj) ≪≫ e.symm⟩).trans i.of_rep⟩

/-- A representative at a signed label is isomorphic to its defining lift. -/
def signedRepIso (b : Bool) (i : SimpleClass C) :
    (signedSimpleEquiv j (b,i)).rep ≅ uniform j b i.rep :=
  SimpleClass.repOfIso (uniform j b i.rep)

end CatLib.SphericalCover
