/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:25:42 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ModuleConjugacy
public import CatLib.Models.GradedVec.Twist.Reindex
public import CatLib.GroupTheory.AssociatorTransgression

/-! # Left and right translations of homogeneous bimodule vectors -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum
open CategoryTheory MonoidalCategory Limits GradedVec GradedVec.SubgroupAlgebra
open scoped Classical MonObj
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {P Q : SubgroupDatum h}
local notation "T" => TwistedGradedVec ω h
local notation "A" => P.alg
local notation "B" => Q.alg
variable (M : Bimod P.alg Q.alg)
local notation "X" => M.X.obj

def basis (P : SubgroupDatum h) (a : P.H) : P.alg.X.obj.obj ⟨a.val⟩ :=
  basisVector P.H (Set.toFinite _) a

theorem basis_product (a b : P.H) :
    μ[(A).X].hom.app ⟨a.val*b.val⟩
      (pureTensor (A).X.obj (A).X.obj rfl (P.basis a) (P.basis b)) =
        (P.ψ a b : k) • P.basis (a*b) := by
  funext v
  exact (multiplication_apply P.H (Set.toFinite _) P.ψ a.property b.property rfl
    (P.basis a) (P.basis b) v).trans (by
      change (P.ψ a b : k) * 1 * 1 = (P.ψ a b : k) * 1
      simp)

section
variable {U V W D E Y : TwistedGradedVec ω h}
omit [Finite G] in
/-- Evaluate an associativity square on three homogeneous vectors. -/
theorem evaluate_assoc (f : U ⊗ V ⟶ D) (g : D ⊗ W ⟶ Y) (i : V ⊗ W ⟶ E) (j : U ⊗ E ⟶ Y)
    (eq : f ▷ W ≫ g = (α_ U V W).hom ≫ U ◁ i ≫ j)
    {a b c d e t : G} (p : a*b = d) (q : d*c = t) (r : b*c = e) (s : a*e = t)
    (x : U.obj.obj ⟨a⟩) (y : V.obj.obj ⟨b⟩) (z : W.obj.obj ⟨c⟩) :
    g.hom.app ⟨t⟩ (pureTensor D.obj W.obj q (f.hom.app ⟨d⟩ (pureTensor U.obj V.obj p x y)) z) =
      (ω a b c : k) • j.hom.app ⟨t⟩
        (pureTensor U.obj E.obj s x (i.hom.app ⟨e⟩ (pureTensor V.obj W.obj r y z))) := by
  subst e
  have w := congrArg (fun m : (U ⊗ V) ⊗ W ⟶ Y =>
    m.hom.app ⟨t⟩ (pureTensor (U.obj ⊗ V.obj) W.obj q (pureTensor U.obj V.obj p x y) z)) eq
  change (g.hom.app ⟨t⟩) ((f.hom ▷ W.obj).app _ _) =
    j.hom.app ⟨t⟩ ((U.obj ◁ i.hom).app _
      ((twistAssociator ω U.obj V.obj W.obj).hom.app _ _)) at w
  simp only [twistAssociator_hom_pureTensor,map_smul] at w
  refine (congrArg (g.hom.app ⟨t⟩) (whiskerRight_pureTensor (U.obj ⊗ V.obj) W.obj q
    f.hom (pureTensor U.obj V.obj p x y) z)).symm.trans (w.trans ?_)
  exact congrArg (fun v => (ω a b c : k) • j.hom.app ⟨t⟩ v)
    (whiskerLeft_pureTensor U.obj (V.obj ⊗ W.obj) s i.hom x (pureTensor V.obj W.obj rfl y z))
end

abbrev fiber (x : G) := (X).obj ⟨x⟩

def left {x y : G} (a : P.H) (p : a.val*x = y) (v : fiber M x) : fiber M y :=
  M.actLeft.hom.app _ (pureTensor (A).X.obj (X) p (P.basis a) v)

def right {x y : G} (a : Q.H) (p : x*a.val = y) (v : fiber M x) : fiber M y :=
  M.actRight.hom.app _ (pureTensor (X) (B).X.obj p v (Q.basis a))

theorem left_assoc {x y t : G} (a b : P.H) (p : b.val*x = y)
    (q : a.val*y = t) (r : (a*b).val*x = t) (v : fiber M x) :
    (P.ψ a b : k) • left M (a*b) r v =
      (ω a b x : k) • left M a q (left M b p v) := by
  have z := evaluate_assoc _ _ _ _ M.left_assoc rfl r p q (P.basis a) (P.basis b) v
  rw [basis_product,pureTensor_smul_left,map_smul] at z
  exact z

theorem middle_assoc {x y z t : G} (a : P.H) (b : Q.H)
    (p : a.val*x = y) (q : y*b.val = t) (r : x*b.val = z) (s : a.val*z = t) (v : fiber M x) :
    right M b q (left M a p v) =
      (ω a x b : k) • left M a s (right M b r v) :=
  evaluate_assoc _ _ _ _ M.middle_assoc p q r s (P.basis a) v (Q.basis b)

theorem right_assoc {x y t : G} (a b : Q.H) (p : x*a.val = y)
    (q : y*b.val = t) (r : x*(a*b).val = t) (v : fiber M x) :
    right M b q (right M a p v) =
      (ω x a b : k) • (Q.ψ a b : k) • right M (a*b) r v := by
  have e : M.actRight ▷ (B).X ≫ M.actRight =
      (α_ M.X (B).X (B).X).hom ≫ M.X ◁ μ[(B).X] ≫ M.actRight := by
    rw [M.right_assoc,Iso.hom_inv_id_assoc]
  have z := evaluate_assoc _ _ _ _ e p q rfl r v (Q.basis a) (Q.basis b)
  rw [basis_product,pureTensor_smul_right,map_smul] at z
  exact z

variable {x y : G}

@[simp] theorem left_smul (a : P.H) (p : a.val*x = y) (s : k) (v : fiber M x) :
    left M a p (s • v) = s • left M a p v := by
  unfold left
  erw [pureTensor_smul_right,map_smul]

@[simp] theorem right_smul (a : Q.H) (p : x*a.val = y) (s : k) (v : fiber M x) :
    right M a p (s • v) = s • right M a p v := by
  unfold right
  erw [pureTensor_smul_left,map_smul]

@[simp] theorem left_zero (a : P.H) (p : a.val*x = y) :
    left M a p 0 = 0 := by
  simpa using left_smul M a p 0 0

@[simp] theorem right_zero (a : Q.H) (p : x*a.val = y) :
    right M a p 0 = 0 := by
  simpa using right_smul M a p 0 0

private theorem unit_scalar (P : SubgroupDatum h) :
    ∃ c : k, η[P.alg.X].hom.app ⟨1⟩ (unitVector rfl) = c • P.basis 1 := by
  exact ⟨_,eq_smul_basisVector P.H (Set.toFinite _) 1 _⟩

private theorem left_unit {a : P.H} (e : a = 1) (p : a.val*x = x)
    {v : fiber M x} (hv : v ≠ 0) : left M a p v ≠ 0 := by
  subst a
  intro hz
  obtain ⟨c,hc⟩ := unit_scalar P
  have w : (λ_ M.X).inv ≫ η[(A).X] ▷ M.X ≫ M.actLeft = 𝟙 _ := by
    rw [M.one_actLeft,Iso.inv_hom_id]
  have z := congrArg (fun m : M.X ⟶ M.X => m.hom.app ⟨x⟩ v) w
  change M.actLeft.hom.app _ ((η[(A).X].hom ▷ X).app _
    ((twistLeftUnitor ω X).inv.app _ v)) = v at z
  erw [twistLeftUnitor_inv_vector ω X (rfl : (1:G) = 1),map_smul,whiskerRight_pureTensor,
    hc,pureTensor_smul_left,map_smul,map_smul] at z
  apply hv
  exact z.symm.trans (by unfold left at hz; rw [hz,smul_zero,smul_zero])

private theorem right_unit {a : Q.H} (e : a = 1) (p : x*a.val = x)
    {v : fiber M x} (hv : v ≠ 0) : right M a p v ≠ 0 := by
  subst a
  intro hz
  obtain ⟨c,hc⟩ := unit_scalar Q
  have w : (ρ_ M.X).inv ≫ M.X ◁ η[(B).X] ≫ M.actRight = 𝟙 _ := by
    rw [M.actRight_one,Iso.inv_hom_id]
  have z := congrArg (fun m : M.X ⟶ M.X => m.hom.app ⟨x⟩ v) w
  change M.actRight.hom.app _ ((X ◁ η[(B).X].hom).app _
    ((twistRightUnitor ω X).inv.app _ v)) = v at z
  erw [twistRightUnitor_inv_vector ω X (rfl : (1:G) = 1),map_smul,whiskerLeft_pureTensor,
    hc,pureTensor_smul_right,map_smul,map_smul] at z
  apply hv
  exact z.symm.trans (by unfold right at hz; rw [hz,smul_zero,smul_zero])

theorem left_ne_zero (a : P.H) (p : a.val*x = y) {v : fiber M x} (hv : v ≠ 0) :
    left M a p v ≠ 0 := by
  subst y
  intro hz
  have z := left_assoc M a⁻¹ a rfl (inv_mul_cancel_left a.val x)
    (by simp) v
  rw [hz,left_zero,smul_zero] at z
  exact (smul_ne_zero (Units.ne_zero _) (left_unit M (inv_mul_cancel a) _ hv)) z

theorem right_ne_zero (a : Q.H) (p : x*a.val = y) {v : fiber M x} (hv : v ≠ 0) :
    right M a p v ≠ 0 := by
  subst y
  intro hz
  have z := right_assoc M a a⁻¹ rfl (mul_inv_cancel_right x a.val)
    (by simp) v
  rw [hz,right_zero] at z
  exact (smul_ne_zero (Units.ne_zero _) (smul_ne_zero (Units.ne_zero _)
    (right_unit M (mul_inv_cancel a) _ hv))) z.symm

end CatLib.TwistedGradedVec.SubgroupDatum
