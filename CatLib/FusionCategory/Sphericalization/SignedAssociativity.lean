/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.Descent
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable

/-! # Associativity of the signed sphericalization coefficients

In the spherical cover every base simple has two lifts. Expanding
associativity between positive lifts gives two terms per middle simple.
Twice this identity minus ordinary associativity is the associativity
identity for the signed differences.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open scoped Classical
namespace CatLib.SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]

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

variable (sd : SelfDualSimples C)
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion

def signedObject (s : Bool) (i : SimpleClass C) : Cover sd :=
  if s then opposite sd (positive sd i) else positive sd i

def signedObjectIso (s : Bool) (i : SimpleClass C) :
    ((simpleClasses sd) (s,i)).rep ≅ signedObject sd s i := by
  let t := comparison sd
  cases s <;> refine SphericalCover.signedRepIso t _ i ≪≫ SphericalCover.isoMk (Iso.refl _) ?_ <;>
    simp [signedObject, SphericalCover.uniform_component, opposite, positive,
      lift, NormalizedLift.opposite_hom, SphericalCover.signScalar, t]

theorem signedOutput (s : Bool) (i j l : SimpleClass C) :
    fusionMultiplicity ℂ (positive sd i) (positive sd j) (signedObject sd s l) = signMultiplicity sd s i j l := by
  cases s
  · exact (fusionMultiplicity_signs sd i j l).1
  · exact (fusionMultiplicity_signs sd i j l).2

private theorem count_symmetry (b : Bool) (i j l : SimpleClass C) :
    signMultiplicity sd b i j l = signMultiplicity sd b l j i ∧
      signMultiplicity sd b i j l = signMultiplicity sd b i l j := by
  have h := signMultiplicity_add sd i j l
  have h₁ := signMultiplicity_add sd l j i
  have h₂ := signMultiplicity_add sd i l j
  rw [fusionMultiplicity_swap_outer _ _ _ (sd j).some] at h
  have u := fusionMultiplicity_swap_last i.rep j.rep l.rep (sd i).some
  have v := fusionMultiplicity_swap_outer i.rep j.rep l.rep (sd j).some
  have a := signedCoefficient_swap_outer sd i j l
  have c := signedCoefficient_swap_last sd i j l
  unfold signedCoefficient at a c
  cases b <;> constructor <;> omega

/-- The coefficients obtained from the genuine cover by setting the sign object
equal to minus one satisfy associativity, in every rank. -/
theorem signedCoefficient_assoc [Fintype (SimpleClass C)] (i j k l : SimpleClass C) :
    ∑ h, signedCoefficient sd i j h * signedCoefficient sd h k l =
      ∑ h, signedCoefficient sd j k h * signedCoefficient sd i h l := by
  classical
  let : Fintype (SimpleClass (Cover sd)) := Fintype.ofEquiv _ (simpleClasses sd)
  let U := fun i j k : SimpleClass C => fusionMultiplicity ℂ i.rep j.rep k.rep
  let P := signMultiplicity sd false
  let M := signMultiplicity sd true
  have right (b : Bool) (i j l : SimpleClass C) :
      fusionMultiplicity ℂ (signedObject sd b i) (positive sd j) (positive sd l) = signMultiplicity sd b i j l := by
    rw [fusionMultiplicity_swap_outer _ _ _ (cover_selfDual sd (positive sd j)).some, signedOutput, ← (count_symmetry sd b i j l).1]
  have middle (b : Bool) (i j l : SimpleClass C) :
      fusionMultiplicity ℂ (positive sd i) (signedObject sd b j) (positive sd l) = signMultiplicity sd b i j l := by
    rw [fusionMultiplicity_swap_last _ _ _ (cover_selfDual sd (positive sd i)).some, signedOutput, ← (count_symmetry sd b i j l).2]
  have cover := numbered_assoc (simpleClasses sd) (fun (z : Bool × SimpleClass C) => signedObject sd z.1 z.2)
    (fun z => signedObjectIso sd z.1 z.2) (false,i) (false,j) (false,k) (false,l)
  change (∑ z : Bool × SimpleClass C, fusionMultiplicity ℂ (positive sd i) (positive sd j) (signedObject sd z.1 z.2) *
      fusionMultiplicity ℂ (signedObject sd z.1 z.2) (positive sd k) (positive sd l)) = ∑ z : Bool × SimpleClass C,
      fusionMultiplicity ℂ (positive sd j) (positive sd k) (signedObject sd z.1 z.2) *
      fusionMultiplicity ℂ (positive sd i) (signedObject sd z.1 z.2) (positive sd l) at cover
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, right, middle, signedOutput] at cover
  have ordinary := numbered_assoc (Equiv.refl (SimpleClass C)) (fun a => a.rep) (fun _ => Iso.refl _) i j k l
  let D (i j k l h : SimpleClass C) := (P i j h : ℤ) * P h k l + (M i j h : ℤ) * M h k l
  have expand (i j k l h : SimpleClass C) : signedCoefficient sd i j h * signedCoefficient sd h k l =
      2 * D i j k l h - (U i j h : ℤ) * U h k l := by
    dsimp only [D, U, P, M, signedCoefficient]
    rw [← signMultiplicity_add sd i j h, ← signMultiplicity_add sd h k l]
    push_cast
    ring
  have Dc : (∑ h, ((P i j h : ℤ) * P h k l + (M i j h : ℤ) * M h k l)) =
      ∑ h, ((P j k h : ℤ) * P i h l + (M j k h : ℤ) * M i h l) := by
    exact_mod_cast (by simpa only [P, M, Finset.sum_add_distrib, add_comm] using cover :
      (∑ h, (P i j h * P h k l + M i j h * M h k l)) = ∑ h, (P j k h * P i h l + M j k h * M i h l))
  have Uc : (∑ h, (U i j h : ℤ) * U h k l) = ∑ h, (U j k h : ℤ) * U i h l := by exact_mod_cast ordinary
  have expand' (h : SimpleClass C) : signedCoefficient sd j k h * signedCoefficient sd i h l =
      2 * ((P j k h : ℤ) * P i h l + (M j k h : ℤ) * M i h l) - (U j k h : ℤ) * U i h l := by
    dsimp only [U,P,M,signedCoefficient]
    rw [← signMultiplicity_add sd j k h, ← signMultiplicity_add sd i h l]
    push_cast
    ring
  simp only [expand i j k l, expand', Finset.sum_sub_distrib, ← Finset.mul_sum, D, Dc, Uc]

end CatLib.SelfDualSphericalization
