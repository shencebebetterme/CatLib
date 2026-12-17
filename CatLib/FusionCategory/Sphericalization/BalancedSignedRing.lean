/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.WeakIntegrality
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable

/-! # Signed structure constants for a fusion category with dual pairs

The positive and negative parts are actual Hom spaces in the cover.
Negating either tensor factor negates the tensor lift, so subtracting
the two multiplicities gives an associative integral multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits CatLib CatLib.FusionCenter
open CatLib.SphericalCover (isoMk uniform signScalar)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
private theorem numbered_assoc [Fintype (SimpleClass C)] {I : Type*} [Fintype I]
    (e : I ≃ SimpleClass C) (X : I → C) (iso : ∀ i, (e i).rep ≅ X i) (i j k l : I) :
    ∑ a, fusionMultiplicity ℂ (X i) (X j) (X a) * fusionMultiplicity ℂ (X a) (X k) (X l) =
      ∑ a, fusionMultiplicity ℂ (X j) (X k) (X a) * fusionMultiplicity ℂ (X i) (X a) (X l) := by
  have h := congrArg (fun M : Matrix (SimpleClass C) (SimpleClass C) ℕ => M (e l) (e k))
    (fusionMatrix_mul_eq_sum ℂ (e i).rep (e j).rep)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply] at h
  simp only [nsmul_eq_mul] at h
  simp_rw [← fusionMultiplicity_congr ℂ (iso _) (iso _) (iso _)]
  rw [e.sum_comp (fun a => fusionMultiplicity ℂ (e i).rep (e j).rep a.rep * fusionMultiplicity ℂ a.rep (e k).rep (e l).rep),
    e.sum_comp (fun a => fusionMultiplicity ℂ (e j).rep (e k).rep a.rep * fusionMultiplicity ℂ (e i).rep a.rep (e l).rep)]
  exact h.symm.trans (Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _)


variable [Fintype (SimpleClass C)]
variable (C)
open scoped CatLib.BalancedCover.Cover

def simpleClasses : Bool × SimpleClass C ≃ SimpleClass (Cover C) :=
  SphericalCover.signedSimpleEquiv (comparison (C := C))

/-- Replace a normalized lift by its negative. -/
def opposite (A : Cover C) : Cover C := ⟨A.obj, A.lift.opposite⟩

/-- Positive intertwiners are exactly morphisms of the two lifted objects. -/
def homPositive (A B : Cover C) :
    (A ⟶ B) ≃ₗ[ℂ] (channelOperator A.lift B.lift).eigenspace 1 where
  toFun f := ⟨f.1, (mem_positive_channels A.lift B.lift f.1).mpr f.2⟩
  invFun f := ⟨f.1, (mem_positive_channels A.lift B.lift f.1).mp f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Negative intertwiners are exactly morphisms from the opposite lift. -/
def homNegative (A B : Cover C) :
    (opposite C A ⟶ B) ≃ₗ[ℂ] (channelOperator A.lift B.lift).eigenspace (-1) :=
  (homPositive C (opposite C A) B).trans (LinearEquiv.ofEq _ _ (by
    ext f
    simp only [Module.End.mem_eigenspace_iff, one_smul, neg_one_smul]
    change ((-1 : ℂ) • A.lift.1.hom) ≫ (doubleDual C).map f ≫ B.lift.1.inv = f ↔
      A.lift.1.hom ≫ (doubleDual C).map f ≫ B.lift.1.inv = -f
    simp [neg_eq_iff_eq_neg]))

/-- The chosen positive lift of a simple representative. -/
def positive (i : SimpleClass C) : Cover C := ⟨i.rep, lift C i.rep⟩

/-- The two sign multiplicities are actual tensor multiplicities in the cover. -/
theorem fusionMultiplicity_signs (i j l : SimpleClass C) :
    fusionMultiplicity ℂ (positive C i) (positive C j) (positive C l) = signMultiplicity C false i j l ∧
    fusionMultiplicity ℂ (positive C i) (positive C j) (opposite C (positive C l)) = signMultiplicity C true i j l :=
  ⟨(homPositive C (positive C l) (positive C i ⊗ positive C j)).finrank_eq,
   (homNegative C (positive C l) (positive C i ⊗ positive C j)).finrank_eq⟩

/-- Multiplication coefficients after imposing the relation that the sign
object acts by minus one. -/
def signedCoefficient (i j l : SimpleClass C) : ℤ :=
  (signMultiplicity C false i j l : ℤ) - signMultiplicity C true i j l

/-- The signed coefficient has the original parity and absolute value bounded
by the original fusion coefficient, as in equation (2.8). -/
theorem signedCoefficient_bounds (i j l : SimpleClass C) :
    |signedCoefficient C i j l| ≤ fusionMultiplicity ℂ i.rep j.rep l.rep ∧
    signedCoefficient C i j l ≡ (fusionMultiplicity ℂ i.rep j.rep l.rep : ℤ) [ZMOD 2] := by
  have h := signMultiplicity_add C i j l
  rw [← h]
  simp only [signedCoefficient, Nat.cast_add]
  constructor
  · rw [abs_le]
    omega
  · rw [Int.modEq_iff_dvd]
    exact ⟨(signMultiplicity C true i j l : ℤ), by ring⟩

def signedObject (s : Bool) (i : SimpleClass C) : Cover C :=
  if s then opposite C (positive C i) else positive C i

def signedObjectIso (s : Bool) (i : SimpleClass C) :
    ((simpleClasses C) (s,i)).rep ≅ signedObject C s i := by
  let t := comparison (C := C)
  cases s <;> refine SphericalCover.signedRepIso t _ i ≪≫ SphericalCover.isoMk (Iso.refl _) ?_ <;>
    simp [signedObject, SphericalCover.uniform_component, opposite, positive,
      lift, NormalizedLift.opposite_hom, SphericalCover.signScalar, t]

/-- The representative upstairs agrees with the canonical positive lift. -/
def positiveRepIso (i : SimpleClass C) : ((simpleClasses C) (false,i)).rep ≅ positive C i :=
  signedObjectIso C false i

private theorem signedOutput (s : Bool) (i j l : SimpleClass C) :
    fusionMultiplicity ℂ (positive C i) (positive C j) (signedObject C s l) = signMultiplicity C s i j l := by
  cases s
  · exact (fusionMultiplicity_signs C i j l).1
  · exact (fusionMultiplicity_signs C i j l).2


/-- Reversing the lift of the first factor reverses the lift of the product. -/
def oppositeTensorLeft (A B : Cover C) : opposite C A ⊗ B ≅ opposite C (A ⊗ B) :=
  isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ ((-1:ℂ) • ((A.lift.1.hom ⊗ₘ B.lift.1.hom) ≫ _)) =
      ((((-1:ℂ) • A.lift.1.hom) ⊗ₘ B.lift.1.hom) ≫ _) ≫ (doubleDual C).map (𝟙 _)
    erw [(doubleDual C).map_id (A.obj ⊗ B.obj), Category.comp_id, Category.id_comp]
    simp only [MonoidalCategory.tensorHom_def,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    rfl)

/-- Reversing the lift of the second factor reverses the lift of the product. -/
def oppositeTensorRight (A B : Cover C) : A ⊗ opposite C B ≅ opposite C (A ⊗ B) :=
  isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ ((-1:ℂ) • ((A.lift.1.hom ⊗ₘ B.lift.1.hom) ≫ _)) =
      ((A.lift.1.hom ⊗ₘ ((-1:ℂ) • B.lift.1.hom)) ≫ _) ≫ (doubleDual C).map (𝟙 _)
    erw [(doubleDual C).map_id (A.obj ⊗ B.obj), Category.comp_id, Category.id_comp]
    simp only [MonoidalCategory.tensorHom_def,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]
    rfl)

private def oppositeHom (A B : Cover C) : (A ⟶ opposite C B) ≃ₗ[ℂ] (opposite C A ⟶ B) where
  toFun f := ⟨f.1, by
    have eq := f.2
    change f.1 ≫ ((-1:ℂ) • B.lift.1.hom) = A.lift.1.hom ≫ (doubleDual C).map f.1 at eq
    change f.1 ≫ B.lift.1.hom = ((-1:ℂ) • A.lift.1.hom) ≫ (doubleDual C).map f.1
    simpa [Linear.comp_smul,Linear.smul_comp] using congrArg Neg.neg eq⟩
  invFun f := ⟨f.1, by
    have eq := f.2
    change f.1 ≫ B.lift.1.hom = ((-1:ℂ) • A.lift.1.hom) ≫ (doubleDual C).map f.1 at eq
    change f.1 ≫ ((-1:ℂ) • B.lift.1.hom) = A.lift.1.hom ≫ (doubleDual C).map f.1
    simpa [Linear.comp_smul,Linear.smul_comp] using congrArg Neg.neg eq⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficients obtained from the genuine cover by setting the sign object
equal to minus one satisfy associativity, in every rank. -/
theorem signedCoefficient_assoc (i j k l : SimpleClass C) :
    ∑ h, signedCoefficient C i j h * signedCoefficient C h k l =
      ∑ h, signedCoefficient C j k h * signedCoefficient C i h l := by
  classical
  let : Fintype (SimpleClass (Cover C)) := Fintype.ofEquiv _ (simpleClasses C)
  let U := fun i j k : SimpleClass C => fusionMultiplicity ℂ i.rep j.rep k.rep
  let P := signMultiplicity C false
  let M := signMultiplicity C true
  have right (b : Bool) (i j l : SimpleClass C) :
      fusionMultiplicity ℂ (signedObject C b i) (positive C j) (positive C l) = signMultiplicity C b i j l := by
    cases b
    · exact (fusionMultiplicity_signs C i j l).1
    · let A := positive C i
      let B := positive C j
      let L := positive C l
      let E := Linear.homCongr ℂ (Iso.refl L) (oppositeTensorLeft C A B)
      exact E.finrank_eq.trans ((oppositeHom C L (A ⊗ B)).finrank_eq.trans (fusionMultiplicity_signs C i j l).2)
  have middle (b : Bool) (i j l : SimpleClass C) :
      fusionMultiplicity ℂ (positive C i) (signedObject C b j) (positive C l) = signMultiplicity C b i j l := by
    cases b
    · exact (fusionMultiplicity_signs C i j l).1
    · let A := positive C i
      let B := positive C j
      let L := positive C l
      let E := Linear.homCongr ℂ (Iso.refl L) (oppositeTensorRight C A B)
      exact E.finrank_eq.trans ((oppositeHom C L (A ⊗ B)).finrank_eq.trans (fusionMultiplicity_signs C i j l).2)
  have cover := numbered_assoc (simpleClasses C) (fun (z : Bool × SimpleClass C) => signedObject C z.1 z.2)
    (fun z => signedObjectIso C z.1 z.2) (false,i) (false,j) (false,k) (false,l)
  change (∑ z : Bool × SimpleClass C, fusionMultiplicity ℂ (positive C i) (positive C j) (signedObject C z.1 z.2) *
      fusionMultiplicity ℂ (signedObject C z.1 z.2) (positive C k) (positive C l)) = ∑ z : Bool × SimpleClass C,
      fusionMultiplicity ℂ (positive C j) (positive C k) (signedObject C z.1 z.2) *
      fusionMultiplicity ℂ (positive C i) (signedObject C z.1 z.2) (positive C l) at cover
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, right, middle, signedOutput] at cover
  have ordinary := numbered_assoc (Equiv.refl (SimpleClass C)) (fun a => a.rep) (fun _ => Iso.refl _) i j k l
  let D (i j k l h : SimpleClass C) := (P i j h : ℤ) * P h k l + (M i j h : ℤ) * M h k l
  have expand (i j k l h : SimpleClass C) : signedCoefficient C i j h * signedCoefficient C h k l =
      2 * D i j k l h - (U i j h : ℤ) * U h k l := by
    dsimp only [D, U, P, M, signedCoefficient]
    rw [← signMultiplicity_add C i j h, ← signMultiplicity_add C h k l]
    push_cast
    ring
  have Dc : (∑ h, ((P i j h : ℤ) * P h k l + (M i j h : ℤ) * M h k l)) =
      ∑ h, ((P j k h : ℤ) * P i h l + (M j k h : ℤ) * M i h l) := by
    exact_mod_cast (by simpa only [P, M, Finset.sum_add_distrib, add_comm] using cover :
      (∑ h, (P i j h * P h k l + M i j h * M h k l)) = ∑ h, (P j k h * P i h l + M j k h * M i h l))
  have Uc : (∑ h, (U i j h : ℤ) * U h k l) = ∑ h, (U j k h : ℤ) * U i h l := by exact_mod_cast ordinary
  have expand' (h : SimpleClass C) : signedCoefficient C j k h * signedCoefficient C i h l =
      2 * ((P j k h : ℤ) * P i h l + (M j k h : ℤ) * M i h l) - (U j k h : ℤ) * U i h l := by
    dsimp only [U,P,M,signedCoefficient]
    rw [← signMultiplicity_add C j k h, ← signMultiplicity_add C i h l]
    push_cast
    ring
  simp only [expand i j k l, expand', Finset.sum_sub_distrib, ← Finset.mul_sum, D, Dc, Uc]


private def toggleIso (s : Bool) (i : SimpleClass C) :
    opposite C (signedObject C s i) ≅ signedObject C (!s) i := by
  cases s
  · exact Iso.refl _
  · exact SphericalCover.isoMk (Iso.refl i.rep) (by
      change 𝟙 _ ≫ (lift C i.rep).1.hom =
        (lift C i.rep).opposite.opposite.1.hom ≫ (doubleDual C).map (𝟙 _)
      simp [NormalizedLift.opposite_hom])

/-- Tensor multiplicities in the double cover have just two values, distinguished
by the product of the three signs. -/
theorem cover_multiplicity (a b c : Bool) (i j l : SimpleClass C) :
    fusionMultiplicity ℂ (signedObject C a i) (signedObject C b j) (signedObject C c l) =
      signMultiplicity C (a ^^ b ^^ c) i j l := by
  have L (b c) : fusionMultiplicity ℂ (signedObject C true i) (signedObject C b j) (signedObject C c l) =
      fusionMultiplicity ℂ (positive C i) (signedObject C b j) (signedObject C (!c) l) := by
    let A := positive C i
    let B := signedObject C b j
    let S := signedObject C c l
    let E := Linear.homCongr ℂ (Iso.refl S) (oppositeTensorLeft C A B)
    exact E.finrank_eq.trans ((oppositeHom C S (A ⊗ B)).finrank_eq.trans
      (fusionMultiplicity_congr ℂ (Iso.refl A) (Iso.refl B) (toggleIso C c l)))
  have R (c) : fusionMultiplicity ℂ (positive C i) (signedObject C true j) (signedObject C c l) =
      fusionMultiplicity ℂ (positive C i) (positive C j) (signedObject C (!c) l) := by
    let A := positive C i
    let B := positive C j
    let S := signedObject C c l
    let E := Linear.homCongr ℂ (Iso.refl S) (oppositeTensorRight C A B)
    exact E.finrank_eq.trans ((oppositeHom C S (A ⊗ B)).finrank_eq.trans
      (fusionMultiplicity_congr ℂ (Iso.refl A) (Iso.refl B) (toggleIso C c l)))
  cases a <;> cases b <;> cases c <;>
    first | exact signedOutput C _ i j l
          | exact (R _).trans (signedOutput C _ i j l)
          | exact (L _ _).trans (signedOutput C _ i j l)
          | exact (L _ _).trans ((R _).trans (signedOutput C _ i j l))

end CatLib.BalancedCover

-- Historical declaration names used by the paper readers.
namespace CatLib.RankFour.DualPairCover
export CatLib.BalancedCover (simpleClasses opposite homPositive homNegative positive
  fusionMultiplicity_signs signedCoefficient signedCoefficient_bounds
  signedObject signedObjectIso positiveRepIso oppositeTensorLeft
  oppositeTensorRight signedCoefficient_assoc cover_multiplicity)
end CatLib.RankFour.DualPairCover
