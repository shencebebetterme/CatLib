/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:31:35 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.NilpotentCenter
public import CatLib.FusionCategory.Witt.WeakGeneration
public import CatLib.FusionCategory.Witt.IntegralPrimePower
public import CatLib.FusionCategory.Witt.SimplePairs
public import CatLib.FusionCategory.Grading.TambaraYamagamiModularization
public import CatLib.FusionCategory.Grading.DeligneTowers
public import CatLib.FusionCategory.Pointed.NormalizedPresentation

public import CatLib.FusionCategory.Witt.Cancellation

/-! # Integral nilpotent modular categories and centers of pointed categories -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical FiniteGroupRepresentations
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}

/-- Integrality passes to any presentation by complementary factors. -/
theorem Product.integral (p : Product X Y Z) (a : IsIntegralFusion (C := X.C) k)
    (b : IsIntegralFusion (C := Y.C) k) : IsIntegralFusion (C := Z.C) k := by
  let := SimpleClass.fintype k Z.C
  intro V
  apply (integralClasses_iff k V).mp
  intro i _
  obtain ⟨⟨x,y⟩,rfl⟩ := p.simplePairs.1.surjective i
  obtain ⟨r,hr⟩ := a x.rep
  obtain ⟨s,hs⟩ := b y.rep
  refine ⟨r*s,?_⟩
  rw [fusionFPDim_iso k (p.simplePairs.2 x y),fusionFPDim_tensor,
    fusionFPDim_map k p.F (fun A B => (Functor.Monoidal.μIso p.F A B).symm)
      (Functor.Monoidal.εIso p.F).symm,
    fusionFPDim_map k p.G (fun A B => (Functor.Monoidal.μIso p.G A B).symm)
      (Functor.Monoidal.εIso p.G).symm,hr,hs,Int.cast_mul]

/-- A normalized graded presentation for the center, retaining the group. -/
def IsTwistedDouble (X : Model k) (G : Type u) [Group G] [Fintype G] : Prop :=
  ∃ (ω : G → G → G → kˣ) (h : IsAssociatorCocycle ω), IsNormalizedAssociator ω ∧
    Nonempty (LinearBraidedEquivalence k X.C (Center (TwistedGradedVec ω h)))

variable {G : Type u} [Group G] [Fintype G]

theorem IsTwistedDouble.nilpotent_iff (w : IsTwistedDouble X G) :
    IsNilpotentFusion X.C ↔ Group.IsNilpotent G := by
  obtain ⟨ω,h,_,⟨e⟩⟩ := w
  rw [← TwistedGradedVec.nilpotent_center_iff h]
  exact ⟨fun a => a.of_equivalence (k := k) e.equiv,
    fun b => b.of_equivalence (k := k) e.symm.equiv⟩

theorem IsTwistedDouble.dimension (w : IsTwistedDouble X G) :
    fusionGlobalFPDim (C := X.C) k = (Fintype.card G : ℝ)^2 := by
  obtain ⟨ω,h,_,⟨e⟩⟩ := w
  rw [fusionGlobalFPDim_equivalence k e.equiv,globalFPDim_center k,TwistedGradedVec.globalFPDim h]

/-- An integral nilpotent center has a pointed Morita presentation with
nilpotent grading group. -/
theorem IsCenter.nilpotent_double (w : IsCenter X) (a : IsIntegralFusion (C := X.C) k)
    (nil : IsNilpotentFusion X.C) :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G), Group.IsNilpotent G ∧ IsTwistedDouble X G := by
  obtain ⟨B,cat,fc,⟨e⟩⟩ := w
  have zi : IsIntegralFusion (C := Center B) k := by
    intro Z
    rw [← fusionFPDim_map k e.symm.equiv.functor
      (fun A B => (Functor.Monoidal.μIso e.symm.equiv.functor A B).symm)
      (Functor.Monoidal.εIso e.symm.equiv.functor).symm]
    exact a _
  have i := (integral_iff_of_dominant k (Center.forget B) (CentralEnd.dominant_forget k)).mp zi
  have n := nil.of_equivalence (k := k) e.equiv
  obtain ⟨P,pt,c⟩ := groupTheoretical_of_integral_nilpotent_center i n
  let := PointedFusionCategory.ofExisting k P.carrier pt
  obtain ⟨t⟩ := c.nonempty_linearBraidedEquivalence
  obtain ⟨G,g,ft,ω,h,norm,E,lin,⟨mon⟩,_⟩ :=
    PointedFusionCategory.exists_normalizedPresentation (C := P.carrier) k
  have w : IsTwistedDouble X G :=
    ⟨ω,h,norm,⟨(e.trans t).trans (braidedEquivalence (k := k) E)⟩⟩
  exact ⟨G,g,ft,w.nilpotent_iff.mp nil,w⟩

omit [CharZero k] in
theorem Product.nilpotent_left (p : Product X Y Z) (nil : IsNilpotentFusion Z.C) :
    IsNilpotentFusion X.C := IsNilpotentFusion.of_embedding k p.F p.ff nil

/-- DGNO, Theorem 1.2. Equivalences are braided and linear. -/
theorem nilpotent_iff_pointed_complement (i : IsIntegralFusion (C := X.C) k) :
    IsNilpotentFusion X.C ↔ ∃ (M : Model k) (G : Type u) (_ : Group G) (_ : Fintype G),
      IsPointedTensorCategory (C := M.C) ∧ Group.IsNilpotent G ∧ IsTwistedDouble (X.tensor M) G := by
  constructor
  · intro nil
    have w := weaklyGroupTheoretical_of_groupTheoretical k
      (groupTheoretical_of_integral_nilpotent_braided i nil)
    obtain ⟨B,_,_,pt,eq⟩ := integral_representative (X := X) w i
    have p : IsPointedTensorCategory (C := B.reverse.C) := pt
    have z := (class_eq_iff_isCenter X B).mp eq
    obtain ⟨G,g,ft,n,t⟩ := z.nilpotent_double
      ((X.tensorProduct B.reverse).integral i (integral_of_pointed k p))
      (nil.deligne k (nilpotent_of_pointed k p))
    exact ⟨B.reverse,G,g,ft,p,n,t⟩
  · rintro ⟨M,G,g,ft,_,n,w⟩
    exact (X.tensorProduct M).nilpotent_left (w.nilpotent_iff.mpr n)


theorem IsTwistedDouble.integral (w : IsTwistedDouble X G) : IsIntegralFusion (C := X.C) k := by
  obtain ⟨ω,h,_,⟨e⟩⟩ := w
  intro V
  rw [← fusionFPDim_map k e.equiv.functor
    (fun A B => (Functor.Monoidal.μIso e.equiv.functor A B).symm)
    (Functor.Monoidal.εIso e.equiv.functor).symm]
  exact integral_center (integral_of_pointed k (TwistedGradedVec.pointed ω h)) _

omit [IsAlgClosed k] [CharZero k] in
theorem IsTwistedDouble.isCenter (w : IsTwistedDouble X G) : IsCenter X := by
  obtain ⟨ω,h,_,e⟩ := w
  exact ⟨TwistedGradedVec ω h,inferInstance,inferInstance,e⟩

end CatLib.Witt
