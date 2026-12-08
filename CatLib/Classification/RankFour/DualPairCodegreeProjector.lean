module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.DualPairSignedRing
public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.Grothendieck.TableCharacter

/-! # Formal codegrees of signed characters

A character of the signed quotient lifts to the cover with a factor of
minus one on the negative representatives. The normalized transfer
idempotent uses the character at the dual. It therefore computes the
correct formal codegree for a nonreal character as well.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits CatLib CatLib.FusionCenter
open CatLib.CharacterProjector
open scoped Classical
namespace CatLib.RankFour.DualPairCover
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Formal-codegree divisibility for any character of the Grothendieck ring,
with the dual on the second factor to include nonreal characters. -/
theorem dual_quotient_is_dimension (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ : GrothendieckRing C →+* ℂ) (hn : dualCodegree χ ≠ 0) :
    ∃ X : C, (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / dualCodegree χ =
      pivotalDimension ℂ p X := by
  let Z := centralInductionObj ℂ (𝟙_ C)
  let F : Z ⟶ Z := (dualCodegree χ)⁻¹ • transferSum p χ
  have idempotent : F ≫ F = F := by
    dsimp only [F]
    rw [Linear.smul_comp, Linear.comp_smul, transferSum_square_dual, smul_smul, smul_smul]
    congr 1
    field_simp
  obtain ⟨X,ht⟩ := pivotalTrace_idempotent_eq_dimension ℂ p _ (congrArg Center.Hom.f idempotent)
  refine ⟨X, ?_⟩
  have tr : underlyingPivotalTrace ℂ p Z F = (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / dualCodegree χ := by
    dsimp only [F]
    rw [map_smul,transferSum_trace p χ hs,smul_eq_mul,mul_comm,←div_eq_mul_inv]
  exact tr.symm.trans ht

variable (C)
open scoped CatLib.RankFour.DualPairCover.Cover

/-- Every signed row gives an actual character of the Grothendieck ring of
the cover, with its prescribed values on every positive and negative simple. -/
theorem character_of_signed_table (d : SimpleClass C → ℂ)
    (hu : d (fusionUnitClass ℂ) = 1)
    (prod : ∀ i j, d i*d j = ∑ l, (signedCoefficient C i j l : ℂ)*d l) :
    ∃ χ : GrothendieckRing (Cover C) →+* ℂ, ∀ b i,
      χ (GrothendieckRing.of (signedObject C b i)) = SphericalCover.signScalar b * d i := by
  let e := simpleClasses C
  let t := (Fintype.equivFin (Bool × SimpleClass C)).symm
  let xs := t.trans e
  let := Fintype.ofEquiv _ xs
  let row (z : Bool × SimpleClass C) := SphericalCover.signScalar z.1 * d z.2
  have val (i j l : Bool × SimpleClass C) :
      fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep =
        signMultiplicity C (i.1 ^^ j.1 ^^ l.1) i.2 j.2 l.2 :=
    (fusionMultiplicity_congr ℂ (signedObjectIso C i.1 i.2) (signedObjectIso C j.1 j.2)
      (signedObjectIso C l.1 l.2)).trans (cover_multiplicity C ..)
  have mult (i j : Bool × SimpleClass C) :
      row i * row j = ∑ l : Bool × SimpleClass C, (fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep : ℂ)* row l := by
    obtain ⟨a,i⟩ := i
    obtain ⟨b,j⟩ := j
    simp only [val,Fintype.sum_prod_type,Fintype.sum_bool]
    cases a <;> cases b <;>
      simp [row,SphericalCover.signScalar,prod,signedCoefficient,sub_mul,Finset.sum_sub_distrib] <;> ring
  have U : e (false,fusionUnitClass ℂ) = fusionUnitClass (C := Cover C) ℂ := by
    let i := fusionUnitClass (C := C) ℂ
    let z : positive C i ≅ 𝟙_ (Cover C) :=
      SphericalCover.isoMk (fusionUnitClassRepIso ℂ) ((comparison (C := C)).hom.naturality _)
    let g := positiveRepIso C i ≪≫ z ≪≫ (fusionUnitClassRepIso (C := Cover C) ℂ).symm
    exact (e (false,i)).of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨g⟩).trans (fusionUnitClass (C := Cover C) ℂ).of_rep)
  have unit : row (t (xs.symm (fusionUnitClass (C := Cover C) ℂ))) ≠ 0 := by
    rw [← U]
    simp [xs,row,SphericalCover.signScalar,hu]
  obtain ⟨χ,hχ⟩ := ModularDimension.character_of_table xs (row ∘ t) unit (fun i j => by
    have m := mult (t i) (t j)
    rw [← t.sum_comp] at m
    exact m)
  refine ⟨χ,fun b i => ?_⟩
  have eq := hχ (t.symm (b,i))
  simp only [xs,Equiv.trans_apply,Function.comp_apply,Equiv.apply_symm_apply] at eq
  rw [← GrothendieckRing.of_iso (signedObjectIso C b i)]
  exact eq


/-- Duality on every signed representative agrees with duality of its
underlying class and preserves its sign. -/
def signedObjectDual (b : Bool) (i : SimpleClass C) :
    signedObject C b (fusionDualClass ℂ i) ≅ ((signedObject C b i)ᘁ : Cover C) := by
  let j := comparison (C := C)
  let base : (fusionDualClass ℂ i).rep ≅ (i.repᘁ : C) := @SimpleClass.repOfIso _ _ _ _ (simple_rightDual ℂ _)
  let uniform (k : SimpleClass C) : signedObject C b k ≅ SphericalCover.uniform j b k.rep :=
    (signedObjectIso C b k).symm ≪≫ SphericalCover.signedRepIso j b k
  exact uniform _ ≪≫ (SphericalCover.uniformFunctor j b).mapIso base ≪≫ uniformDual C b i.rep ≪≫ dualIso (uniform i)

/-- A signed character supplies the quotient of the intrinsic dimension by
its formal codegree as an algebraic integer (including nonreal rows). -/
theorem signed_quotient (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (d : SimpleClass C → ℂ) (hu : d (fusionUnitClass ℂ) = 1)
    (prod : ∀ i j, d i*d j = ∑ l, (signedCoefficient C i j l : ℂ)*d l)
    (hn : (∑ i, d i * d (fusionDualClass ℂ i)) ≠ 0) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / (∑ i, d i*d (fusionDualClass ℂ i))) := by
  let e := simpleClasses C
  let : Fintype (SimpleClass (Cover C)) := Fintype.ofEquiv _ e
  obtain ⟨χ,val⟩ := character_of_signed_table C d hu prod
  have value (b : Bool) (i) : χ (GrothendieckRing.of (e (b,i)).rep) = SphericalCover.signScalar b*d i :=
    (congrArg χ (GrothendieckRing.of_iso (signedObjectIso C b i))).trans (val b i)
  have dual (b : Bool) (i) : χ (GrothendieckRing.of ((e (b,i)).repᘁ : Cover C)) =
      SphericalCover.signScalar b*d (fusionDualClass ℂ i) := by
    let g := (dualIso (signedObjectIso C b i)).symm ≪≫ (signedObjectDual C b i).symm
    exact (congrArg χ (GrothendieckRing.of_iso g)).trans (val b _)
  have code : dualCodegree χ = 2 * ∑ i, d i*d (fusionDualClass ℂ i) := by
    unfold dualCodegree
    rw [← e.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
    simp [value,dual,SphericalCover.signScalar,two_mul]
  have nz : dualCodegree χ ≠ 0 := code ▸ mul_ne_zero (by norm_num) hn
  obtain ⟨X,hX⟩ := dual_quotient_is_dimension (coverPivotal C) (coverPivotal_spherical C) χ nz
  have integral : IsIntegral ℤ _ := hX ▸ pivotalDimension_isIntegral ℂ (coverPivotal C) X
  rw [globalPivotalDimension_twice C (coverPivotal C) (coverPivotal_dimension C) s, code] at integral
  simpa only [mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)] using integral

end CatLib.RankFour.DualPairCover
