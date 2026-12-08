module

public import CatLib.FusionRing.PairedBasisQuotient
public import CatLib.FusionCategory.Sphericalization.RepresentationLift

/-! # The ordinary Grothendieck ring as the positive quotient of the spherical cover -/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory Limits BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] forgetMonoidal
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The negative lift of the unit in the intrinsic spherical cover. -/
def signClass : GrothendieckRing (Cover C) := GrothendieckRing.of (opposite C (𝟙_ (Cover C)))

/-- The ring homomorphism induced by forgetting the lift. -/
def forgetGrothendieckRing : GrothendieckRing (Cover C) →+* GrothendieckRing C := by
  let F := SphericalCover.forget (SphericalCover.fourthSquare (comparison (C := C)))
  obtain ⟨hl,hc⟩ := forgetExact C
  exact ModularDimension.pullCharacter F (RingHom.id _)

@[simp] theorem forgetGrothendieckRing_of (A : Cover C) :
    forgetGrothendieckRing C (GrothendieckRing.of A) = GrothendieckRing.of A.obj := by
  unfold forgetGrothendieckRing
  exact GrothendieckRing.lift_of ..

/-- An isomorphism of lifts also identifies their negatives. -/
def oppositeIso {A B : Cover C} (e : A ≅ B) : opposite C A ≅ opposite C B :=
  SphericalCover.isoMk ((SphericalCover.forget _).mapIso e) (by
    change e.hom.1 ≫ ((-1:ℂ) • B.lift.1.hom) = ((-1:ℂ) • A.lift.1.hom) ≫ (doubleDual C).map e.hom.1
    rw [Linear.smul_comp,Linear.comp_smul,e.hom.2])

/-- The class of ε acts on the right by reversing the sign of every object. -/
theorem mul_signClass (A : Cover C) :
    GrothendieckRing.of A * signClass C = GrothendieckRing.of (opposite C A) :=
  (GrothendieckRing.of_tensor _ _).symm.trans
    (GrothendieckRing.of_iso (oppositeTensorRight C A _ ≪≫ oppositeIso C (ρ_ A)))

/-- The class of ε acts on the left by the same involution. -/
theorem signClass_mul (A : Cover C) :
    signClass C * GrothendieckRing.of A = GrothendieckRing.of (opposite C A) :=
  (GrothendieckRing.of_tensor _ _).symm.trans
    (GrothendieckRing.of_iso (oppositeTensorLeft C _ A ≪≫ oppositeIso C (λ_ A)))

/-- The sign class is an involution in the center of the integral ring,
including for a noncommutative Grothendieck ring. -/
theorem signClass_central_involution :
    (∀ a, Commute (signClass C) a) ∧ signClass C ^ 2 = 1 := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  constructor
  · intro a
    change signClass C * a = a * signClass C
    rw [←(simpleBasis (C := Cover C) ℂ).sum_repr a]
    simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,simpleBasis_apply,
      signClass_mul,mul_signClass]
  · rw [sq]
    change GrothendieckRing.of (opposite C (𝟙_ (Cover C))) * signClass C = _
    rw [mul_signClass,←GrothendieckRing.of_unit]
    apply GrothendieckRing.of_iso
    exact SphericalCover.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ _ = ((𝟙_ (Cover C)).lift.opposite.opposite.1.hom) ≫ (doubleDual C).map (𝟙 _)
      simp [NormalizedLift.opposite_hom])

/-- The positive quotient identifies both lifts of each simple with the
same distinguished basis element downstairs. -/
theorem exists_ordinaryQuotientEquiv :
    let J := TwoSidedIdeal.span ({signClass C - 1} : Set (GrothendieckRing (Cover C)))
    ∃ φ : J.ringCon.Quotient ≃+* GrothendieckRing C, ∀ A : Cover C,
      φ (J.ringCon.mk' (GrothendieckRing.of A)) = GrothendieckRing.of A.obj := by
  intro J
  let E := simpleClasses C
  let := Fintype.ofEquiv (Bool × SimpleClass C) E
  let B := (simpleBasis (C:=Cover C) ℂ).reindex E.symm
  let D := simpleBasis (C:=C) ℂ
  have row (b : Bool) (i : SimpleClass C) : B (b,i) = GrothendieckRing.of (signedObject C b i) :=
    (Module.Basis.reindex_apply ..).trans ((simpleBasis_apply ℂ _).trans
      (GrothendieckRing.of_iso (signedObjectIso C b i)))
  have forget (b : Bool) (i : SimpleClass C) : forgetGrothendieckRing C (B (b,i)) = D i := by
    rw [row,forgetGrothendieckRing_of]
    rw [show D i = GrothendieckRing.of i.rep from simpleBasis_apply ..]
    cases b <;> rfl
  obtain ⟨φ,eq⟩ := exists_pairedBasisQuotientEquiv B D (signClass C) (forgetGrothendieckRing C)
    forget (by rw [signClass,forgetGrothendieckRing_of]; exact GrothendieckRing.of_unit)
    (fun i => by rw [row,row,mul_signClass]; rfl)
  exact ⟨φ,fun A => (eq _).trans (forgetGrothendieckRing_of C A)⟩

end CatLib.IntrinsicSphericalization
