module

public import CatLib.Models.GradedVec.Twist.LineAssociator

/-! # Detecting cohomology on the homogeneous lines

A strong monoidal structure on the identity of graded vector spaces is detected
by its tensorators on k_a ⊗ k_b. Their scalars form a two-cochain j with ω = η δj.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory

/-- If End(X) = k via the scalar map, every automorphism of X is a unit scalar. -/
theorem exists_unit_smul_id {k : Type*} [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {X : C} (h : Function.Bijective (algebraMap k (End X))) (e : X ≅ X) :
    ∃ j : kˣ, e.hom = (j : k) • 𝟙 X := by
  let t := (Units.mapEquiv (AlgEquiv.ofBijective (Algebra.ofId k (End X)) h).toMulEquiv).trans (Aut.unitsEndEquivAut X)
  obtain ⟨j, hj⟩ := t.surjective (Aut.of e)
  have eq := congrArg (fun a : Aut X => a.asIso.hom) hj
  change (algebraMap k (End X) (j : k)).asHom = e.hom at eq
  exact ⟨j, by simpa [Algebra.algebraMap_eq_smul_one] using eq.symm⟩

namespace TwistedGradedVec
open GradedVec
universe u
variable {k G : Type u} [Field k] [Group G] {ω η : G → G → G → kˣ}
  (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η)

/-- The associator of Vec_G^ω restricted to a triple of lines, with the endpoints
written as ordinary convolutions. -/
def lineAssociator (ω : G → G → G → kˣ) (a b c : G) :
    (line k a ⊗ line k b) ⊗ line k c ≅ line k a ⊗ line k b ⊗ line k c :=
  ObjectProperty.isoMk (IsFinite k G) (twistAssociator ω (line k a).obj (line k b).obj (line k c).obj)

theorem lineAssociator_hom (a b c : G) :
    (lineAssociator ω a b c).hom = (ω a b c : k) • (α_ (line k a) (line k b) (line k c)).hom :=
  ObjectProperty.hom_ext (IsFinite k G) (twistAssociator_lines ω a b c)

section
variable [(changeTwist hω hη).functor.Monoidal]

/-- A tensorator for the identity on graded spaces is an automorphism of each X ⊗ Y. -/
def tensoratorAut (X Y : GradedVec k G) : X ⊗ Y ≅ X ⊗ Y :=
  Functor.Monoidal.μIso (changeTwist hω hη).functor X Y

theorem tensoratorAut_natural {X Y X' Y' : GradedVec k G} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (tensoratorAut hω hη X' Y').hom = (tensoratorAut hω hη X Y).hom ≫ (f ⊗ₘ g) :=
  Functor.LaxMonoidal.μ_natural (changeTwist hω hη).functor f g

/-- The tensorator on two homogeneous lines is the scalar j(a,b) on their product. -/
theorem exists_lineTensoratorScalar (a b : G) :
    ∃ j : kˣ, (tensoratorAut hω hη (line k a) (line k b)).hom = (j : k) • 𝟙 _ :=
  exists_unit_smul_id (bijective_algebraMap_end_of_iso (lineTensorIso k a b).symm (line_scalars k _)) _

/-- The scalar j(a,b) depends only on the isomorphism classes of the two lines. -/
theorem tensoratorAut_hom_of_iso {X Y : GradedVec k G} {a b : G} {r : k}
    (hr : (tensoratorAut hω hη (line k a) (line k b)).hom = r • 𝟙 _)
    (e : X ≅ line k a) (f : Y ≅ line k b) :
    (tensoratorAut hω hη X Y).hom = r • 𝟙 _ := by
  apply (cancel_mono (e ⊗ᵢ f).hom).mp
  change _ ≫ (e.hom ⊗ₘ f.hom) = _ ≫ _
  rw [← tensoratorAut_natural, hr]
  simp

end

/-- The identity on underlying graded spaces admits a tensor structure exactly when
the source and target differ by a two-cochain coboundary. -/
theorem changeTwist_monoidal_iff :
    Nonempty (changeTwist hω hη).functor.Monoidal ↔ AssociatorCohomologous ω η := by
  constructor
  · rintro ⟨m⟩
    let := m
    choose j hj using exists_lineTensoratorScalar hω hη
    refine ⟨j, fun a b c => ?_⟩
    let X := line k a
    let Y := line k b
    let Z := line k c
    have left := tensoratorAut_hom_of_iso hω hη (hj (a*b) c) (lineTensorIso k a b) (Iso.refl Z)
    have right := tensoratorAut_hom_of_iso hω hη (hj a (b*c)) (Iso.refl X) (lineTensorIso k b c)
    have eq :
        (tensoratorAut hω hη X Y).hom ▷ Z ≫
          (tensoratorAut hω hη (X ⊗ Y) Z).hom ≫ (lineAssociator ω a b c).hom =
        (lineAssociator η a b c).hom ≫ X ◁ (tensoratorAut hω hη Y Z).hom ≫ (tensoratorAut hω hη X (Y ⊗ Z)).hom :=
      Functor.LaxMonoidal.associativity (changeTwist hω hη).functor X Y Z
    rw [left, right, hj a b, hj b c, lineAssociator_hom, lineAssociator_hom] at eq
    change ((j a b : k) • 𝟙 (X ⊗ Y)) ▷ Z ≫
        ((j (a*b) c : k) • 𝟙 ((X ⊗ Y) ⊗ Z)) ≫ ((ω a b c : k) • (α_ X Y Z).hom) =
      ((η a b c : k) • (α_ X Y Z).hom) ≫ X ◁ ((j b c : k) • 𝟙 (Y ⊗ Z)) ≫ ((j a (b*c) : k) • 𝟙 (X ⊗ Y ⊗ Z)) at eq
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
      whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, smul_smul] at eq
    let iso := (lineTensorIso k a b ⊗ᵢ Iso.refl Z) ≪≫ lineTensorIso k (a*b) c
    let : Simple ((X ⊗ Y) ⊗ Z) := Simple.of_iso iso
    have hn : (α_ X Y Z).hom ≠ 0 := by
      intro hz
      exact Simple.not_isZero _ (Limits.IsZero.of_mono_eq_zero _ hz)
    have unitsEq : j a b * (j (a*b) c * ω a b c) = η a b c * (j b c * j a (b*c)) := by
      apply Units.ext
      apply smul_left_injective k hn
      simpa only [Units.val_mul, mul_comm, mul_left_comm, mul_assoc] using eq
    rw [associatorCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq']
    simpa only [mul_comm, mul_left_comm, mul_assoc] using unitsEq
  · rintro ⟨j, hj⟩
    exact ⟨gaugeMonoidal hω hη hj⟩

end TwistedGradedVec
end CatLib
